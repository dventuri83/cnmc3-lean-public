/-
# Sanity checks of the definitions of Section 2

First, we compute `SD` for three pairs of distributions. Second, we show that adversaries
with an arbitrary output, instead of one bit, give the same definition of security. Third, we check that `Code.IsSecure` is not vacuous:

The 1-state code with `Σ = ℳ = {0,1}`, `Dec(x) = x` and `Enc(μ) = μ` is broken by one query. The
constant tampering function `1` gives the answer `same` if the codeword is `1`, and another answer
if the codeword is `0`. We check that the definition of Section 2 sees this: the code is not
`(1, ε)`-secure for any `ε < 1`, against each of the super-strong and of the strong oracle.
-/
import CnmcLean.Lower.Results

open Finset Classical

namespace Paper

/-! ### Three examples for `SD` -/

/-- The law of a bit that is `true` with probability `p/4` -/
noncomputable def bit4 (p : ℕ) (hp : p ≤ 4) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (p : ENNReal) / 4 else ((4 - p : ℕ) : ENNReal) / 4) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_cancel' hp]
    exact ENNReal.div_self (by simp) (by simp))

/-- A fair coin and a coin with `Pr[1] = 1/4` have distance `½(|1/2 - 1/4| + |1/2 - 3/4|) = 1/4`. -/
theorem SD_example_coins : SD (bit4 2 (by norm_num)) (bit4 1 (by norm_num)) = 1 / 4 := by
  unfold SD bit4
  rw [tsum_fintype, Fintype.sum_bool]
  simp [PMF.ofFintype_apply, ENNReal.toReal_div]
  norm_num [abs_of_pos, abs_of_neg]

/-- The uniform distributions on `{0,1}` and on `{0,1,2,3}` have distance `1/2`. -/
theorem SD_example_unif : SD (unif ({0, 1} : Finset (Fin 4)) (by simp)) (unif univ univ_nonempty) = 1 / 2 := by
  unfold SD
  rw [tsum_fintype]
  simp only [unif_toReal, Fin.sum_univ_four]
  simp
  norm_num [abs_of_pos, abs_of_neg]

/-- Two different constants have distance `1`, here on the infinite set of all finite bit strings. -/
theorem SD_example_strings : SD (PMF.pure [true]) (PMF.pure ([] : List Bool)) = 1 := by
  unfold SD
  rw [tsum_eq_sum (s := {[true], []})]
  · simp [PMF.pure_apply]; norm_num
  · intro b hb; simp at hb; simp [PMF.pure_apply, hb]

/-! ### Adversaries with an arbitrary output -/

/-- The game of Definition 2.3 for an adversary whose output is in an arbitrary set `Out`. -/
noncomputable def TamperOut {t : ℕ} {Sg : Fin t → Type} {M Out : Type} {q : ℕ} (kind : Kind)
    (C : Code Sg M) (A : M → M → PMF (Algorithm (Tampering Sg) (Answer Sg M) Out q)) (μ₀ μ₁ : M)
    (b : Bool) : PMF Out := do
  let γ ← C.Enc (if b then μ₁ else μ₀)
  let a ← A μ₀ μ₁
  return a.run (oracle kind C.Dec μ₀ μ₁ γ) .alive

/-- Remark after Definition 2.3: the definition does not change if the adversary can output any value
and its advantage is the statistical distance of its two outputs, because the adversary can apply the
best distinguisher to its output. -/
theorem Code.isSecure_iff_anyOutput {t : ℕ} {Sg : Fin t → Type} {M : Type} (C : Code Sg M)
    (kind : Kind) (q : ℕ) (ε : ℝ) : C.IsSecure kind q ε ↔ ∀ μ₀ μ₁ : M, μ₀ ≠ μ₁ → ∀ (Out : Type)
      (A : M → M → PMF (Algorithm (Tampering Sg) (Answer Sg M) Out q)),
      SD (TamperOut kind C A μ₀ μ₁ false) (TamperOut kind C A μ₀ μ₁ true) ≤ ε := by
  refine ⟨fun h μ₀ μ₁ hne Out A => ?_, fun h μ₀ μ₁ hne A => ?_⟩
  · refine SD_le_of_events fun E => ?_
    let F : Out → Bool := fun o => decide (o ∈ E)
    let A' : Adversary Sg M q := fun a b => (A a b).map (Algorithm.post F)
    have hT : ∀ b, Tamper kind C A' μ₀ μ₁ b = (TamperOut kind C A μ₀ μ₁ b).map F := by
      intro b
      have e : TamperOut kind C A μ₀ μ₁ b = (A μ₀ μ₁).bind fun a =>
          (C.Enc (if b then μ₁ else μ₀)).map
            fun γ => a.run (oracle kind C.Dec μ₀ μ₁ γ) .alive := by
        change (C.Enc _).bind (fun γ => (A μ₀ μ₁).bind fun a => PMF.pure _) = _
        rw [PMF.bind_comm]
        rfl
      rw [Tamper_eq, e, PMF.map_bind, PMF.bind_map]
      refine congrArg _ (funext fun a => ?_)
      simp only [Function.comp, PMF.map_comp]
      exact congrArg (fun G => PMF.map G _) (funext fun γ => Algorithm.run_post F _ a _)
    have h1 := event_le_add_SD (Tamper kind C A' μ₀ μ₁ false) (Tamper kind C A' μ₀ μ₁ true) {true}
    have h2 := h μ₀ μ₁ hne A'
    rw [C.advantage_eq] at h2
    have hE : F ⁻¹' {true} = E := by ext o; simp [F]
    rw [hT, hT, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, hE, ← hT, ← hT] at h1
    linarith
  · rw [C.advantage_eq]
    exact h μ₀ μ₁ hne Bool A

/-! ### An insecure code -/

/-- `Dec(x) = x`, `Enc(μ) = μ`. -/
noncomputable def idCode : Code (fun _ : Fin 1 => Bool) Bool where
  Enc μ := PMF.pure fun _ => μ
  Dec γ := some (γ 0)
  correct μ := PMF.pure_bind _ _

theorem idCode_not_secure {kind : Kind} (hk : kind ≠ .weak) {ε : ℝ} (hε : ε < 1) :
    ¬ idCode.IsSecure kind 1 ε := by
  classical
  intro h
  let a : Algorithm (Tampering fun _ : Fin 1 => Bool) (Answer (fun _ : Fin 1 => Bool) Bool) Bool 1 :=
    .query (fun _ _ => true) fun a => .output (decide (a = .same))
  have h1 := h true false (by simp) fun _ _ => PMF.pure a
  rw [advantage_one idCode] at h1
  · linarith
  · intro γ
    have hf : Tampering.apply (fun _ _ => true) γ = fun _ => true := rfl
    constructor
    · intro hγ
      have : γ = fun _ => true := by
        funext i; rw [Subsingleton.elim i 0]; exact Option.some.inj hγ
      subst this
      have hf' : Tampering.apply (Sg := fun _ : Fin 1 => Bool) (fun _ _ => true) (fun _ => true) =
          fun _ => true := rfl
      simp only [a, Algorithm.run, oracle, hf', ite_true, decide_true]
    · intro hγ
      have hne : (fun _ => true) ≠ γ := by
        intro e
        rw [← e] at hγ
        exact absurd (Option.some.inj hγ) (by simp)
      cases kind
      · simp [a, Algorithm.run, oracle, hf, hne, idCode, lastStep]
      · simp [a, Algorithm.run, oracle, hf, hne, idCode, lastStep]
      · exact absurd rfl hk

end Paper
