/-
# Section 2 of the paper: split-state codes and continuous non-malleability

This file contains the definitions of Section 2 of the paper, written as in the paper. It uses
only Mathlib. The main theorems of the paper are stated with these definitions in
`PaperTheorems.lean`. All the other files are proofs: their definitions do not have to be compared
with the paper, because Lean checks that they imply the statements of `PaperTheorems.lean`.

Notation: `PMF α` is Mathlib's type of the (discrete) probability distributions on `α`. In a
`do` block with values in `PMF`, `let x ← D` samples `x` from `D`, and `return y` outputs `y`.
-/
import Mathlib

open Classical

namespace Paper

noncomputable section

/-! ### Statistical distance -/

/-- `SD(X; Y) = ½ ∑_a |Pr[X = a] − Pr[Y = a]|`, for the laws `P` of `X` and `P'` of `Y`. -/
def SD {α : Type} (P P' : PMF α) : ℝ :=
  (1 / 2) * ∑' a, |(P a).toReal - (P' a).toReal|

/-- The uniform distribution on a nonempty finite set `Y`: every element of `Y` has probability
`1/|Y|`. -/
def unif {α : Type} (Y : Finset α) (h : Y.Nonempty) : PMF α :=
  PMF.ofFinset (fun a => if a ∈ Y then (Y.card : ENNReal)⁻¹ else 0) Y
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simpa using h.ne_empty) (by simp))
    (fun _ ha => by simp [ha])

/-! ### Split-state codes (Definition 2.1) -/

variable {t : ℕ}

/-- The points of `Σ_1 × ⋯ × Σ_t`. The alphabets `Σ_1, …, Σ_t` can be different. -/
abbrev Word (Sg : Fin t → Type) := (i : Fin t) → Sg i

/-- Definition 2.1: a `t`-split-state code. `Enc` is randomised, `Dec` is deterministic, the value
`none` of `Dec` is `⊥`, and `Pr[Dec(Enc(μ)) = μ] = 1` for every message `μ`. -/
structure Code (Sg : Fin t → Type) (M : Type) where
  Enc : M → PMF (Word Sg)
  Dec : Word Sg → Option M
  correct : ∀ μ, (do let γ ← Enc μ; return Dec γ) = PMF.pure (some μ)

/-! ### Tampering and the oracles (Definition 2.2) -/

/-- The set `F_t`: the tuples `f = (f_1, …, f_t)` of functions `f_i : Σ_i → Σ_i`. -/
abbrev Tampering (Sg : Fin t → Type) := (i : Fin t) → Sg i → Sg i

/-- `f(γ) = (f_1(γ_1), …, f_t(γ_t))`. -/
def Tampering.apply {Sg : Fin t → Type} (f : Tampering Sg) (γ : Word Sg) : Word Sg :=
  fun i => f i (γ i)

/-- The three kinds of oracle. -/
inductive Kind
  | superStrong | strong | weak

/-- The answers of the oracles: `same`, `⊥`, a codeword or a message. -/
inductive Answer (Sg : Fin t → Type) (M : Type)
  | same
  | bot
  | codeword (γ : Word Sg)
  | message (μ : M)

/-- The flag of the oracle. -/
inductive Flag
  | alive | dead

/-- The last step of the oracle, for a tampered codeword `γ' ≠ γ` with `Dec(γ') = μ ≠ ⊥`.
The super-strong oracle returns `γ'`, the strong one returns `μ`, and the weak one, for the two
messages `μ₀, μ₁`, returns `same` if `μ ∈ {μ₀, μ₁}`, and `μ` otherwise. -/
def lastStep {Sg : Fin t → Type} {M : Type} (μ₀ μ₁ : M) (γ' : Word Sg) (μ : M) :
    Kind → Answer Sg M
  | .superStrong => .codeword γ'
  | .strong => .message μ
  | .weak => if μ = μ₀ ∨ μ = μ₁ then .same else .message μ

/-- Definition 2.2: the non-malleability oracle that holds `γ`. Given the flag and a query `f`, it
returns the answer and the new flag. (Only the weak oracle uses `μ₀, μ₁`.) -/
def oracle {Sg : Fin t → Type} {M : Type} (kind : Kind) (Dec : Word Sg → Option M) (μ₀ μ₁ : M)
    (γ : Word Sg) : Flag → Tampering Sg → Answer Sg M × Flag
  | .dead, _ => (.bot, .dead)
  | .alive, f =>
      if f.apply γ = γ then (.same, .alive)
      else match Dec (f.apply γ) with
        | none => (.bot, .dead)
        | some μ => (lastStep μ₀ μ₁ (f.apply γ) μ kind, .alive)

/-! ### Adversaries and the security game (Definition 2.3) -/

/-- A deterministic interactive algorithm that asks at most `q` queries and then gives an output
in `Out`. It either stops with an output, or it asks a query `f` and continues in a way that
depends on the answer. -/
inductive Algorithm (Query Ans Out : Type) : ℕ → Type
  | output {q : ℕ} (o : Out) : Algorithm Query Ans Out q
  | query {q : ℕ} (f : Query) (next : Ans → Algorithm Query Ans Out q) :
      Algorithm Query Ans Out (q + 1)

/-- The output of the algorithm when an oracle with a flag answers its queries. -/
def Algorithm.run {Query Ans Out : Type} (O : Flag → Query → Ans × Flag) :
    {q : ℕ} → Algorithm Query Ans Out q → Flag → Out
  | _, .output o, _ => o
  | _, .query f next, flag => (next (O flag f).1).run O (O flag f).2

/-- An adaptive, computationally unbounded adversary `A` that makes at most `q` queries and outputs
one bit (`true` is `1`). It gets `μ₀, μ₁` as input and it is randomised, i.e. it is a distribution on
deterministic algorithms (first sample the coins of `A`, then run `A` with these coins). -/
abbrev Adversary (Sg : Fin t → Type) (M : Type) (q : ℕ) :=
  M → M → PMF (Algorithm (Tampering Sg) (Answer Sg M) Bool q)

/-- Definition 2.3: the game `Tamper_A(μ₀, μ₁, b)`. Sample `γ ← Enc(μ_b)`, run `A` on input
`μ₀, μ₁` with the oracle that holds `γ`, whose flag is initially `alive`, and return the bit
that `A` outputs. -/
def Tamper {Sg : Fin t → Type} {M : Type} {q : ℕ} (kind : Kind) (C : Code Sg M)
    (A : Adversary Sg M q) (μ₀ μ₁ : M) (b : Bool) : PMF Bool := do
  let γ ← C.Enc (if b then μ₁ else μ₀)
  let a ← A μ₀ μ₁
  return a.run (oracle kind C.Dec μ₀ μ₁ γ) .alive

/-- Definition 2.3: the advantage of `A` for the pair `μ₀, μ₁`, i.e.
`|Pr[Tamper_A(μ₀, μ₁, 0) = 1] − Pr[Tamper_A(μ₀, μ₁, 1) = 1]|`. -/
def Code.advantage {Sg : Fin t → Type} {M : Type} {q : ℕ} (C : Code Sg M) (kind : Kind)
    (A : Adversary Sg M q) (μ₀ μ₁ : M) : ℝ :=
  |(Tamper kind C A μ₀ μ₁ false true).toReal - (Tamper kind C A μ₀ μ₁ true true).toReal|

/-- Definition 2.3(i): the code is `(q, ε)`-secure. -/
def Code.IsSecure {Sg : Fin t → Type} {M : Type} (C : Code Sg M) (kind : Kind) (q : ℕ) (ε : ℝ) :
    Prop :=
  ∀ μ₀ μ₁ : M, μ₀ ≠ μ₁ → ∀ A : Adversary Sg M q, C.advantage kind A μ₀ μ₁ ≤ ε

/-- Definition 2.3(ii): the code is `ε`-continuously non-malleable. The code and `ε` are fixed
before `q`. -/
def Code.IsCNM {Sg : Fin t → Type} {M : Type} (C : Code Sg M) (kind : Kind) (ε : ℕ → ℝ) : Prop :=
  ∀ q : ℕ, C.IsSecure kind q (ε q)

/-! ### Non-malleable extractors (Definition 2.6) -/

/-- `{0,1}^n`. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- `H_∞(X) ≥ k` for a random variable `X` with law `X`: every value has probability at most
`2^{-k}`. -/
def HasMinEntropy {α : Type} (X : PMF α) (k : ℝ) : Prop := ∀ x, (X x).toReal ≤ (2 : ℝ) ^ (-k)

/-- Definition 2.6: `Ext` is a `(k, ε)`-non-malleable extractor. The two laws are those of
`(Ext(X,Y), Ext(g(X),h(Y)))` and `(U_ℓ, Ext(g(X),h(Y)))`. -/
def IsNMExt {n l : ℕ} (Ext : Bits n → Bits n → Bits l) (k ε : ℝ) : Prop :=
  ∀ X Y : PMF (Bits n), HasMinEntropy X k → HasMinEntropy Y k →
    ∀ g h : Bits n → Bits n, ((∀ x, g x ≠ x) ∨ (∀ y, h y ≠ y)) →
      SD (do let x ← X; let y ← Y; return (Ext x y, Ext (g x) (h y)))
        (do let x ← X; let y ← Y; let u ← unif Finset.univ Finset.univ_nonempty
            return (u, Ext (g x) (h y))) ≤ ε

/-! ### The CRS model (Definition 2.5) -/

/-- Definition 2.5: a `t`-split-state code in the CRS model (without correctness). -/
structure CRSCode (Crs : Type) (Sg : Fin t → Type) (M : Type) where
  Gen : PMF Crs
  Enc : Crs → M → PMF (Word Sg)
  Dec : Crs → Word Sg → Option M

/-- The code is `(1-ν)`-correct: with probability at least `1-ν` over `crs ← Gen`, we have
`Pr[Dec(crs, Enc(crs, μ)) = μ] = 1` for every `μ`. -/
def CRSCode.IsCorrect {Crs : Type} {Sg : Fin t → Type} {M : Type} (C : CRSCode Crs Sg M) (ν : ℝ) :
    Prop :=
  1 - ν ≤ (C.Gen.toOuterMeasure
    {crs | ∀ μ, (do let γ ← C.Enc crs μ; return C.Dec crs γ) = PMF.pure (some μ)}).toReal

/-- The security game in the CRS model: first sample `crs ← Gen`, which the encoder and the
oracle use, and which `A` gets as an additional input. -/
def CRSCode.Tamper {Crs : Type} {Sg : Fin t → Type} {M : Type} {q : ℕ} (kind : Kind)
    (C : CRSCode Crs Sg M) (A : Crs → Adversary Sg M q) (μ₀ μ₁ : M) (b : Bool) : PMF Bool := do
  let crs ← C.Gen
  let γ ← C.Enc crs (if b then μ₁ else μ₀)
  let a ← A crs μ₀ μ₁
  return a.run (oracle kind (C.Dec crs) μ₀ μ₁ γ) .alive

/-- The advantage of `A` for the pair `μ₀, μ₁` in the CRS model. -/
def CRSCode.advantage {Crs : Type} {Sg : Fin t → Type} {M : Type} {q : ℕ} (C : CRSCode Crs Sg M)
    (kind : Kind) (A : Crs → Adversary Sg M q) (μ₀ μ₁ : M) : ℝ :=
  |(C.Tamper kind A μ₀ μ₁ false true).toReal - (C.Tamper kind A μ₀ μ₁ true true).toReal|

/-- `(q, ε)`-security in the CRS model. -/
def CRSCode.IsSecure {Crs : Type} {Sg : Fin t → Type} {M : Type} (C : CRSCode Crs Sg M)
    (kind : Kind) (q : ℕ) (ε : ℝ) : Prop :=
  ∀ μ₀ μ₁ : M, μ₀ ≠ μ₁ → ∀ A : Crs → Adversary Sg M q, C.advantage kind A μ₀ μ₁ ≤ ε

end

end Paper
