/-
# Rules for fixing random variables

Lemmas used to move between the fibres of the proofs: conditioning that agrees on the support,
the unconditioned distance as a fibre sum, fixing a variable independent of `X` keeps
`H̃∞(X | ·)` (`condMinEnt_markov`), and the distance of `Y` from uniform averaged over the fibres of
a variable independent of `Y` (`sum_sdU_fib_indep`).
-/
import Pseudorandom.Prob.Ext

open Finset

namespace Prob

variable {Ω α β ρ ζ ζ' γ δ' : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype ρ] [DecidableEq ρ] [Fintype ζ] [DecidableEq ζ] [Fintype ζ']
  [DecidableEq ζ'] [Fintype γ] [DecidableEq γ] [Fintype δ'] [DecidableEq δ']

lemma fib_ne_zero {P : Ω → ℝ} {W : Ω → γ} {w : γ} {ω : Ω} (h : fib P W w ω ≠ 0) :
    W ω = w ∧ P ω ≠ 0 := by
  unfold fib at h; split_ifs at h with hw
  · exact ⟨hw, h⟩
  · exact absurd rfl h

/-- Conditioning that is, on the support, a function of `C`. -/
lemma dev_le_of_ae {P : Ω → ℝ} {R : Ω → ρ} {C : Ω → ζ} {C' : Ω → ζ'} (g : ζ → ζ')
    (h : ∀ ω, P ω ≠ 0 → C' ω = g (C ω)) : dev P R C' ≤ dev P R C := by
  have e : dev P R C' = dev P R (fun ω => g (C ω)) := by
    unfold dev
    congr 1
    refine sum_congr rfl fun r _ => sum_congr rfl fun z _ => ?_
    rw [law_congr_ae (X := fun ω => (R ω, C' ω)) (Y := fun ω => (R ω, g (C ω)))
      (fun ω hω => by rw [h ω hω]), law_congr_ae h]
  rw [e]; exact dev_comp_le P R C g

lemma dev_congr_out {P : Ω → ℝ} {R R' : Ω → ρ} (C : Ω → ζ) (h : ∀ ω, P ω ≠ 0 → R ω = R' ω) :
    dev P R C = dev P R' C := by
  unfold dev
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun z _ => ?_
  rw [law_congr_ae (X := fun ω => (R ω, C ω)) (Y := fun ω => (R' ω, C ω))
    (fun ω hω => by rw [h ω hω])]

lemma fib_congr_ae {P : Ω → ℝ} {D D' : Ω → γ} (h : ∀ ω, P ω ≠ 0 → D ω = D' ω) (d : γ) :
    fib P D d = fib P D' d := by
  funext ω; unfold fib
  by_cases hω : P ω = 0
  · simp [hω]
  · rw [h ω hω]

lemma dev_unit (P : Ω → ℝ) (R : Ω → ρ) : dev P R (fun _ => ()) = sdU P R := by
  unfold dev sdU
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_unique]
  congr 2
  · exact law_congr P fun ω => by simp

/-- The distance of `R` from uniform given `C`, as a sum over the fibres of `C`. -/
lemma dev_eq_sum_sdU (P : Ω → ℝ) (R : Ω → ρ) (C : Ω → ζ) :
    dev P R C = ∑ c, sdU (fib P C c) R := by
  rw [← dev_congr_cond P R (fun c => ((), c)) (fun p => p.2) (fun _ => rfl) (fun _ => rfl),
    dev_pair]
  exact sum_congr rfl fun c _ => dev_unit _ _

lemma markov_comp {P : Ω → ℝ} {X : Ω → α} {Z : Ω → ζ} {Y : Ω → β} (f : α → γ) (g : β → δ')
    (h : Markov P X Z Y) : Markov P (fun ω => f (X ω)) Z (fun ω => g (Y ω)) :=
  fun z => indep_comp f g (h z)

/-- Fixing a variable `Y` with `X ↔ Z ↔ Y` keeps `H̃∞(X | Z)`. -/
lemma condMinEnt_markov [Nonempty α] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → α} {Z : Ω → ζ} {Y : Ω → β}
    {k : ℝ} (hM : Markov P X Z Y) (h : CondMinEnt P X Z k) :
    CondMinEnt P X (fun ω => (Z ω, Y ω)) k := by
  classical
  obtain ⟨b, hb, hs⟩ := h
  refine ⟨fun zy => if law P Z zy.1 = 0 then 0 else
    b zy.1 * law P (fun ω => (Y ω, Z ω)) (zy.2, zy.1) / law P Z zy.1, fun x zy => ?_, ?_⟩
  · obtain ⟨z, y⟩ := zy
    have e1 : law P (fun ω => (X ω, (Z ω, Y ω))) (x, (z, y)) =
        law (fib P Z z) (fun ω => (X ω, Y ω)) (x, y) := by
      rw [law_fib]; exact law_congr P fun ω => by simp [Prod.ext_iff]; tauto
    simp only
    split_ifs with hz
    · rw [e1]
      have := law_eq_zero_of_mass_zero (fib_nonneg hP Z z) (by rw [mass_fib]; exact hz)
        (fun ω => (X ω, Y ω)) (x, y)
      rw [this]
    · have hz0 : 0 < law P Z z := lt_of_le_of_ne (law_nonneg hP Z z) (Ne.symm hz)
      rw [e1, le_div_iff₀ hz0]
      have hI := hM z (x, y).1 (x, y).2
      rw [mass_fib] at hI
      rw [hI, law_fib, law_fib]
      exact mul_le_mul_of_nonneg_right (hb x z) (law_nonneg hP _ _)
  · rw [Fintype.sum_prod_type]
    refine le_trans (sum_le_sum fun z _ => ?_) hs
    by_cases hz : law P Z z = 0
    · simp only [hz, ite_true, sum_const_zero]
      exact (law_nonneg hP _ _).trans (hb (Classical.arbitrary α) z)
    · simp only [hz, ite_false]
      rw [← sum_div, ← mul_sum]
      have : ∑ y, law P (fun ω => (Y ω, Z ω)) (y, z) = law P Z z := law_snd P Y Z z
      rw [this, mul_div_assoc, div_self hz, mul_one]

/-- Averaged over the fibres of a variable `D` independent of `Y`, the distance of `Y` from
uniform does not change. -/
lemma sum_sdU_fib_indep {Q : Ω → ℝ} (hQ : ∀ ω, 0 ≤ Q ω) {D : Ω → γ} {Y : Ω → ρ}
    (hI : Indep Q D Y) : ∑ d, sdU (fib Q D d) Y = sdU Q Y := by
  by_cases hM : mass Q = 0
  · have h0 : ∀ d, sdU (fib Q D d) Y = 0 := fun d => by
      unfold sdU
      simp [mass_fib, law_fib, law_eq_zero_of_mass_zero hQ hM]
    simp only [h0, sum_const_zero]
    unfold sdU; simp [law_eq_zero_of_mass_zero hQ hM, hM]
  have hM0 : 0 < mass Q := lt_of_le_of_ne (mass_nonneg hQ) (Ne.symm hM)
  have e : ∀ d y, law (fib Q D d) Y y - mass (fib Q D d) / Fintype.card ρ =
      law Q D d / mass Q * (law Q Y y - mass Q / Fintype.card ρ) := by
    intro d y
    rw [mass_fib, law_fib]
    have h1 := hI d y
    rw [law_congr Q (X := fun ω => (D ω, Y ω)) (Y := fun ω => (Y ω, D ω)) (b := (y, d))
      fun ω => by simp [Prod.ext_iff, and_comm]] at h1
    field_simp
    linear_combination h1
  unfold sdU
  simp_rw [e, abs_mul, abs_of_nonneg (div_nonneg (law_nonneg hQ D _) hM0.le)]
  rw [← mul_sum]; congr 1
  rw [← sum_mul_sum, ← sum_div, sum_law, show (∑ ω, Q ω) = mass Q from rfl, div_self hM, one_mul]

/-- Shifting the output by a bijection that depends only on the conditioning does not change the
distance from uniform (in [CL22]: `R = R_A + R_B` with `R_B` fixed). -/
lemma dev_shift (P : Ω → ℝ) (R : Ω → ρ) (C : Ω → ζ) (φ : ζ → ρ ≃ ρ) :
    dev P (fun ω => φ (C ω) (R ω)) C = dev P R C := by
  unfold dev
  congr 1
  rw [sum_comm, sum_comm (s := (univ : Finset ρ))]
  refine sum_congr rfl fun z _ => ?_
  refine Fintype.sum_equiv (φ z).symm _ _ fun r => ?_
  congr 2
  exact law_congr P fun ω => by
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; subst h2; exact ⟨by rw [← h1]; simp, rfl⟩
    · rintro ⟨h1, h2⟩; subst h2; exact ⟨by rw [h1]; simp, rfl⟩

end Prob
