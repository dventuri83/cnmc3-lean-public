/-
# Simulation-based security (Appendix A.5, Proposition A.3)
-/
import CnmcLean.Oracles

open Classical

namespace Paper

noncomputable section

/-- A simulator: a randomised interactive algorithm with the same interface as the oracle. In each
round it receives a query, and it returns an answer. It keeps a state between the rounds, and it
does not receive any message as input. -/
structure Simulator (Query Ans : Type) where
  State : Type
  init : PMF State
  answer : State → Query → PMF (Ans × State)

/-- The output of an algorithm when the simulator, in a given state, answers its queries. -/
def Algorithm.runSim {Query Ans Out : Type} (S : Simulator Query Ans) :
    {q : ℕ} → Algorithm Query Ans Out q → S.State → PMF Out
  | _, .output o, _ => return o
  | _, .query f next, s => do
      let r ← S.answer s f
      (next r.1).runSim S r.2

/-- `A^S`: the output of the adversary `A` when `S` answers its queries. -/
def withSimulator {Query Ans : Type} {q : ℕ} (A : PMF (Algorithm Query Ans Bool q))
    (S : Simulator Query Ans) : PMF Bool := do
  let s ← S.init
  let a ← A
  a.runSim S s

variable {t : ℕ} {Sg : Fin t → Type} {M : Type}

/-- `A^{O_{Enc(μ)}}`: the output of the adversary `A` with access to the oracle that holds a codeword
sampled from `Enc(μ)`. (The super-strong and the strong oracle ignore the two messages of the game,
see `oracle_messages`, and thus we can write `μ, μ` there.) -/
def withOracle {q : ℕ} (kind : Kind) (C : Code Sg M)
    (A : PMF (Algorithm (Tampering Sg) (Answer Sg M) Bool q)) (μ : M) : PMF Bool := do
  let γ ← C.Enc μ
  let a ← A
  return a.run (oracle kind C.Dec μ μ γ) .alive

lemma oracle_messages {kind : Kind} (hk : kind ≠ .weak) (Dec : Word Sg → Option M)
    (μ₀ μ₁ μ₀' μ₁' : M) (γ : Word Sg) :
    oracle kind Dec μ₀ μ₁ γ = oracle kind Dec μ₀' μ₁' γ := by
  funext s f
  cases s with
  | dead => rfl
  | alive =>
    cases kind
    · rfl
    · rfl
    · exact absurd rfl hk

/-- The game of Definition 2.3 is `A(μ₀, μ₁)^{O_{Enc(μ_b)}}`. -/
lemma Tamper_eq_withOracle {q : ℕ} {kind : Kind} (hk : kind ≠ .weak) (C : Code Sg M)
    (A : Adversary Sg M q) (μ₀ μ₁ : M) (b : Bool) :
    Tamper kind C A μ₀ μ₁ b = withOracle kind C (A μ₀ μ₁) (if b then μ₁ else μ₀) := by
  unfold Tamper withOracle
  simp only [oracle_messages hk C.Dec μ₀ μ₁ (if b then μ₁ else μ₀) (if b then μ₁ else μ₀)]

/-- The simulator of Proposition A.3(i): it samples `γ ← Enc(μ*)`, and then it answers the queries
exactly as the oracle that holds `γ` does. Its state consists of `γ` and of the flag. -/
def oracleSimulator (kind : Kind) (C : Code Sg M) (μs : M) :
    Simulator (Tampering Sg) (Answer Sg M) where
  State := Word Sg × Flag
  init := (C.Enc μs).map fun γ => (γ, .alive)
  answer s f := PMF.pure
    ((oracle kind C.Dec μs μs s.1 s.2 f).1, (s.1, (oracle kind C.Dec μs μs s.1 s.2 f).2))

lemma runSim_oracleSimulator {Out : Type} {q : ℕ} (kind : Kind) (C : Code Sg M) (μs : M)
    (a : Algorithm (Tampering Sg) (Answer Sg M) Out q) (γ : Word Sg) (s : Flag) :
    a.runSim (oracleSimulator kind C μs) (γ, s) =
      PMF.pure (a.run (oracle kind C.Dec μs μs γ) s) := by
  induction a generalizing s with
  | output o => rfl
  | query f next ih => exact (PMF.pure_bind _ _).trans (ih _ _)

/-- `A^S` has the same distribution as `A^{O_{Enc(μ*)}}`. -/
lemma withSimulator_oracleSimulator {q : ℕ} (kind : Kind) (C : Code Sg M) (μs : M)
    (A : PMF (Algorithm (Tampering Sg) (Answer Sg M) Bool q)) :
    withSimulator A (oracleSimulator kind C μs) = withOracle kind C A μs := by
  have h : withSimulator A (oracleSimulator kind C μs) = (C.Enc μs).bind fun γ =>
      A.bind fun a => a.runSim (oracleSimulator kind C μs) (γ, .alive) :=
    PMF.bind_map (C.Enc μs) (fun γ => ((γ, .alive) : Word Sg × Flag))
      fun s => A.bind fun a => a.runSim (oracleSimulator kind C μs) s
  rw [h]
  simp only [runSim_oracleSimulator]
  rfl

/-- Proposition A.3(i): fix the super-strong or the strong oracle. If the code is `(q, ε)`-secure,
then there is a simulator `S` such that, for every adversary `A` with at most `q` queries and for
every `μ`, we have `SD(A^{O_{Enc(μ)}}; A^S) ≤ ε`. The simulator does not depend on `A`. -/
theorem simulation_of_game [Nonempty M] {kind : Kind} (hk : kind ≠ .weak) (C : Code Sg M) {q : ℕ}
    {ε : ℝ} (hε : 0 ≤ ε) (hsec : C.IsSecure kind q ε) :
    ∃ S : Simulator (Tampering Sg) (Answer Sg M), ∀
      (A : PMF (Algorithm (Tampering Sg) (Answer Sg M) Bool q)) (μ : M),
      SD (withOracle kind C A μ) (withSimulator A S) ≤ ε := by
  obtain ⟨μs⟩ := ‹Nonempty M›
  refine ⟨oracleSimulator kind C μs, fun A μ => ?_⟩
  rw [withSimulator_oracleSimulator]
  by_cases hμ : μ = μs
  · rw [hμ, SD_self]; exact hε
  · -- the adversary that ignores its input and runs `A`
    have := hsec μ μs hμ fun _ _ => A
    rw [C.advantage_eq, Tamper_eq_withOracle hk, Tamper_eq_withOracle hk] at this
    simpa using this

/-- Proposition A.3(ii): conversely, suppose that for every adversary `A` with at most `q` queries
there is a simulator `S_A` with `SD(A^{O_{Enc(μ)}}; A^{S_A}) ≤ ε` for every `μ`. Then, the code is
`(q, 2ε)`-secure. -/
theorem game_of_simulation {kind : Kind} (hk : kind ≠ .weak) (C : Code Sg M) {q : ℕ} {ε : ℝ}
    (h : ∀ A : PMF (Algorithm (Tampering Sg) (Answer Sg M) Bool q),
      ∃ S : Simulator (Tampering Sg) (Answer Sg M),
        ∀ μ : M, SD (withOracle kind C A μ) (withSimulator A S) ≤ ε) :
    C.IsSecure kind q (2 * ε) := by
  intro μ₀ μ₁ _ A
  obtain ⟨S, hS⟩ := h (A μ₀ μ₁)
  rw [C.advantage_eq, Tamper_eq_withOracle hk, Tamper_eq_withOracle hk]
  calc _ ≤ SD (withOracle kind C (A μ₀ μ₁) μ₀) (withSimulator (A μ₀ μ₁) S) +
        SD (withSimulator (A μ₀ μ₁) S) (withOracle kind C (A μ₀ μ₁) μ₁) := SD_triangle _ _ _
    _ ≤ ε + ε := add_le_add (hS μ₀) (by rw [SD_comm]; exact hS μ₁)
    _ = 2 * ε := by ring

end

end Paper
