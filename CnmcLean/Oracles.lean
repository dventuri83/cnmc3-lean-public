/-
# Relations between the oracles, and the number of queries (Remark 2.4)
-/
import CnmcLean.Section2Proofs

open Classical

namespace Paper

noncomputable section

section Algorithms

variable {Query Ans Ans' Out : Type}

/-- An algorithm with at most `q` queries is also one with at most `q' ≥ q` queries. -/
def Algorithm.weaken : {q : ℕ} → Algorithm Query Ans Out q → (q' : ℕ) → q ≤ q' →
    Algorithm Query Ans Out q'
  | _, .output o, _, _ => .output o
  | _, .query f next, q' + 1, h => .query f fun a => (next a).weaken q' (Nat.le_of_succ_le_succ h)

lemma Algorithm.run_weaken (O : Flag → Query → Ans × Flag) {q : ℕ}
    (a : Algorithm Query Ans Out q) (q' : ℕ) (h : q ≤ q') (s : Flag) :
    (a.weaken q' h).run O s = a.run O s := by
  induction a generalizing q' s with
  | output o => simp [weaken, run]
  | query f next ih =>
    cases q' with
    | zero => omega
    | succ q' => simp only [weaken, run]; exact ih _ _ _ _

/-- The algorithm that applies `g` to every answer that it receives, and continues as `a`. -/
def Algorithm.simulate (g : Ans → Ans') : {q : ℕ} → Algorithm Query Ans' Out q →
    Algorithm Query Ans Out q
  | _, .output o => .output o
  | _, .query f next => .query f fun a => (next (g a)).simulate g

/-- If each answer of `O'` is the image under `g` of the answer of `O`, then `a` with the oracle `O'`
can be simulated with the oracle `O`, with the same number of queries. -/
lemma Algorithm.run_simulate (g : Ans → Ans') (O : Flag → Query → Ans × Flag)
    (O' : Flag → Query → Ans' × Flag) (h : ∀ s f, O' s f = (g (O s f).1, (O s f).2)) {q : ℕ}
    (a : Algorithm Query Ans' Out q) (s : Flag) : (a.simulate g).run O s = a.run O' s := by
  induction a generalizing s with
  | output o => rfl
  | query f next ih => simp only [simulate, run, h]; exact ih _ _

end Algorithms

variable {t : ℕ} {Sg : Fin t → Type} {M : Type}

/-- Security for `q'` queries implies security for `q ≤ q'` queries. -/
theorem Code.IsSecure.of_le {C : Code Sg M} {kind : Kind} {q q' : ℕ} {ε : ℝ}
    (h : C.IsSecure kind q' ε) (hq : q ≤ q') : C.IsSecure kind q ε := by
  intro μ₀ μ₁ hne A
  have := h μ₀ μ₁ hne (fun m m' => (A m m').map fun a => a.weaken q' hq)
  rw [C.advantage_eq, Tamper_eq, Tamper_eq] at this ⊢
  simpa only [PMF.bind_map, Function.comp_def, Algorithm.run_weaken] using this

/-- Simulation of one oracle with another one. -/
lemma Code.IsSecure.of_simulate {C : Code Sg M} {kind kind' : Kind} {q : ℕ} {ε : ℝ}
    (h : C.IsSecure kind q ε) (g : M → M → Answer Sg M → Answer Sg M)
    (hg : ∀ μ₀ μ₁ γ s f, oracle kind' C.Dec μ₀ μ₁ γ s f =
      (g μ₀ μ₁ (oracle kind C.Dec μ₀ μ₁ γ s f).1, (oracle kind C.Dec μ₀ μ₁ γ s f).2)) :
    C.IsSecure kind' q ε := by
  intro μ₀ μ₁ hne A
  have key : ∀ b, Tamper kind C (fun m m' => (A m m').map fun a => a.simulate (g m m')) μ₀ μ₁ b =
      Tamper kind' C A μ₀ μ₁ b := by
    intro b
    rw [Tamper_eq, Tamper_eq, PMF.bind_map]
    refine congrArg _ (funext fun a => ?_)
    refine congrArg (fun F => PMF.map F _) (funext fun γ => ?_)
    exact Algorithm.run_simulate (g μ₀ μ₁) _ _ (hg μ₀ μ₁ γ) a .alive
  rw [C.advantage_eq, ← key, ← key, ← C.advantage_eq]
  exact h μ₀ μ₁ hne _

/-- Remark 2.4: super-strong security implies strong security. Each answer of the strong oracle is
a function of the answer of the super-strong one. -/
theorem Code.IsSecure.strong {C : Code Sg M} {q : ℕ} {ε : ℝ} (h : C.IsSecure .superStrong q ε) :
    C.IsSecure .strong q ε := by
  refine h.of_simulate (fun _ _ a => match a with
    | .codeword γ => match C.Dec γ with
      | none => .bot
      | some μ => .message μ
    | a => a) fun μ₀ μ₁ γ s f => ?_
  cases s with
  | dead => rfl
  | alive =>
    simp only [oracle]
    split_ifs
    · rfl
    · cases hD : C.Dec (f.apply γ) with
      | none => rfl
      | some μ => simp [lastStep, hD]

/-- Remark 2.4: strong security implies weak security. The adversary knows `μ₀` and `μ₁`, and it
replaces these two answers with `same`. -/
theorem Code.IsSecure.weak {C : Code Sg M} {q : ℕ} {ε : ℝ} (h : C.IsSecure .strong q ε) :
    C.IsSecure .weak q ε := by
  refine h.of_simulate (fun μ₀ μ₁ a => match a with
    | .message μ => if μ = μ₀ ∨ μ = μ₁ then .same else .message μ
    | a => a) fun μ₀ μ₁ γ s f => ?_
  cases s with
  | dead => rfl
  | alive =>
    simp only [oracle]
    split_ifs
    · rfl
    · cases hD : C.Dec (f.apply γ) with
      | none => rfl
      | some μ => simp [lastStep]

end

end Paper
