/-
# Leakage: the definition (Definition A.4)

The game of Definition 2.3, where the adversary can also ask for leakage from the states. All the
definitions on leakage that have to be compared with the paper are in this file. It uses only the
definitions of `Section2.lean`.
-/
import CnmcLean.Section2

open Classical

namespace Paper

noncomputable section

variable {t : ℕ}

/-- Definition A.4: the leakage oracle `𝒪^leak_γ`, which holds `γ`. A leakage query is a pair `(i, g)` with `g : Σ_i → {0,1}^{|g|}`;
the length `|g|` is `l` in Lean.
The answer is `⊥` (`none`) if the flag is `dead`, and `g(γ_i)` otherwise. The flag is that of the
non-malleability oracle; a leakage query does not change it. -/
def leakOracle {Sg : Fin t → Type} (γ : Word Sg) (i : Fin t) {l : ℕ} (g : Sg i → Bits l) :
    Flag → Option (Bits l)
  | .dead => none
  | .alive => some (g (γ i))

/-- A deterministic interactive algorithm that, for every sequence of answers, asks at most `q`
tampering queries and leakage queries of total length at most `lam`, and then gives an output in
`Out`. It either stops with an output, or it asks a tampering query `f`, or it asks a leakage query
`(i, g)` of any length `l`, and it continues in a way that depends on the answer. -/
inductive LeakAlgorithm (Sg : Fin t → Type) (M Out : Type) : ℕ → ℕ → Type
  | output {q lam : ℕ} (o : Out) : LeakAlgorithm Sg M Out q lam
  | tamper {q lam : ℕ} (f : Tampering Sg) (next : Answer Sg M → LeakAlgorithm Sg M Out q lam) :
      LeakAlgorithm Sg M Out (q + 1) lam
  | leak {q lam : ℕ} (i : Fin t) (l : ℕ) (g : Sg i → Bits l)
      (next : Option (Bits l) → LeakAlgorithm Sg M Out q lam) :
      LeakAlgorithm Sg M Out q (l + lam)

/-- The output of the algorithm when the oracle `O` answers its tampering queries and the leakage
oracle that holds `γ` answers its leakage queries. The two oracles share the flag. -/
def LeakAlgorithm.run {Sg : Fin t → Type} {M Out : Type}
    (O : Flag → Tampering Sg → Answer Sg M × Flag) (γ : Word Sg) :
    {q lam : ℕ} → LeakAlgorithm Sg M Out q lam → Flag → Out
  | _, _, .output o, _ => o
  | _, _, .tamper f next, flag => (next (O flag f).1).run O γ (O flag f).2
  | _, _, .leak i _ g next, flag => (next (leakOracle γ i g flag)).run O γ flag

/-- An adversary with leakage. As in Definition 2.3, it gets `μ₀, μ₁` as input, it is randomised and
it outputs one bit. -/
abbrev LeakAdversary (Sg : Fin t → Type) (M : Type) (q lam : ℕ) :=
  M → M → PMF (LeakAlgorithm Sg M Bool q lam)

/-- Definition A.4: the game `LeakTamper_A(μ₀, μ₁, b)`: the game of Definition 2.3, where `A` has access to both
oracles. The common flag is initially `alive`. -/
def LeakTamper {Sg : Fin t → Type} {M : Type} {q lam : ℕ} (kind : Kind) (C : Code Sg M)
    (A : LeakAdversary Sg M q lam) (μ₀ μ₁ : M) (b : Bool) : PMF Bool := do
  let γ ← C.Enc (if b then μ₁ else μ₀)
  let a ← A μ₀ μ₁
  return a.run (oracle kind C.Dec μ₀ μ₁ γ) γ .alive

/-- The advantage of `A` for the pair `μ₀, μ₁` in the game with leakage. -/
def Code.leakAdvantage {Sg : Fin t → Type} {M : Type} {q lam : ℕ} (C : Code Sg M) (kind : Kind)
    (A : LeakAdversary Sg M q lam) (μ₀ μ₁ : M) : ℝ :=
  |(LeakTamper kind C A μ₀ μ₁ false true).toReal - (LeakTamper kind C A μ₀ μ₁ true true).toReal|

/-- Definition A.4: the code is `(q, λ, ε)`-leakage-secure. -/
def Code.IsLeakageSecure {Sg : Fin t → Type} {M : Type} (C : Code Sg M) (kind : Kind) (q lam : ℕ)
    (ε : ℝ) : Prop :=
  ∀ μ₀ μ₁ : M, μ₀ ≠ μ₁ → ∀ A : LeakAdversary Sg M q lam, C.leakAdvantage kind A μ₀ μ₁ ≤ ε

end

end Paper
