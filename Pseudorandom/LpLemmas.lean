-- Ported from lean-bourgain (Daniel Weber, Apache-2.0), https://github.com/Command-Master/lean-bourgain
import Mathlib
import Pseudorandom.Compat
import Pseudorandom.APAP.Prereqs.FourierTransform.Compact
import Pseudorandom.APAP.Prereqs.FourierTransform.Discrete
import Pseudorandom.APAP.Prereqs.LpNorm.Compact
import Pseudorandom.APAP.Prereqs.Inner.Hoelder.Compact
import Pseudorandom.APAP.Prereqs.Inner.Hoelder.Discrete
import Pseudorandom.APAP.Prereqs.Convolution.Discrete.Basic
import Pseudorandom.APAP.Prereqs.Convolution.Compact

set_option exponentiation.threshold 2000
open scoped Pseudorandom
open MeasureTheory

variable
   {α : Type*} [αnonempty: Nonempty α] [Fintype α] [AddCommGroup α]
   {β : Type*} [Nonempty β] [Fintype β] [AddCommGroup β]
   {𝕜 : Type*}
   [RCLike 𝕜]
   (a b : α → 𝕜)

open Real Finset

open scoped NNReal BigOperators

omit [AddCommGroup α] in
theorem l1Norm_le_sqrt_card_mul_l2Norm :
    ‖a‖_[1] ≤ Real.sqrt (Fintype.card α) * ‖a‖_[2] := by
  rw [dL1Norm_eq_sum_norm, dL2Norm_eq_sum_norm, ← one_div, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖a i‖)

omit [AddCommGroup α] in
lemma lpNorm_eq_card_rpow_mul_nlpNorm (p : NNReal) (hp : p ≠ 0) :
    ‖a‖_[p] = (Fintype.card α)^(p.toReal⁻¹) * ‖a‖ₙ_[p] := calc
  ‖a‖_[p] = (∑ i, ‖a i‖ ^ (p.toReal)) ^ (p.toReal⁻¹) := dLpNorm_eq_sum_norm hp ..
  _ = (Fintype.card α * 𝔼 i, ‖a i‖ ^ (p.toReal)) ^ (p.toReal⁻¹) := by
    simp only [Fintype.card_mul_expect]
  _ = (Fintype.card α)^(p.toReal⁻¹) * (𝔼 i, ‖a i‖ ^ (p.toReal)) ^ (p.toReal⁻¹) := by
    rw [mul_rpow (by positivity)]
    apply expect_nonneg
    intros
    positivity
  _ = (Fintype.card α)^(p.toReal⁻¹) * ‖a‖ₙ_[p] := by
    rw [cLpNorm_eq_expect_norm hp]

omit [AddCommGroup α] in
lemma lpNorm_le_card_rpow_mul_linftyNorm (p : NNReal) (hp : p ≠ 0) :
    ‖a‖_[p] ≤ (Fintype.card α)^(p.toReal⁻¹) * ‖a‖_[⊤] := calc
  ‖a‖_[p] = (∑ i, ‖a i‖ ^ (p.toReal)) ^ (p.toReal⁻¹) := dLpNorm_eq_sum_norm hp ..
  _ ≤ (∑ __ : α, ‖a‖_[⊤] ^ (p.toReal)) ^ (p.toReal⁻¹) := by
    gcongr with i
    exact norm_le_dLinftyNorm
  _ = (Fintype.card α * ‖a‖_[⊤] ^ (p.toReal)) ^ (p.toReal⁻¹) := by
    simp
  _ = (Fintype.card α)^(p.toReal⁻¹) * (‖a‖_[⊤] ^ (p.toReal)) ^ (p.toReal⁻¹) := by
    rw [mul_rpow (by positivity) (by positivity)]
  _ = (Fintype.card α)^(p.toReal⁻¹) * ‖a‖_[⊤] := by
    congr
    rw [← rpow_mul (by positivity), mul_inv_cancel₀ (by simpa using hp), rpow_one]

omit αnonempty [AddCommGroup α] in
lemma l2Inner_le_l1Norm_mul_linftyNorm :
    ‖⟪a, b⟫_[𝕜]‖ ≤ ‖a‖_[1] * ‖b‖_[⊤] := by
  rw [RCLike.wInner_one_eq_sum, dL1Norm_eq_sum_norm, sum_mul]
  refine (norm_sum_le ..).trans ?_
  apply sum_le_sum
  intro i _
  simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj]
  rw [mul_comm]
  gcongr
  exact norm_le_dLinftyNorm

omit αnonempty [AddCommGroup α] in
lemma l2Norm_le_sqrt_l1Norm_mul_linftyNorm (a : α → ℝ) :
    ‖a‖_[2] ≤ Real.sqrt (‖a‖_[1] * ‖a‖_[⊤]) := by
  apply Real.le_sqrt_of_sq_le
  rw [dL2Norm_sq_eq_sum_norm, dL1Norm_eq_sum_norm, sum_mul]
  apply sum_le_sum
  intro i _
  rw [sq]
  gcongr
  exact norm_le_dLinftyNorm
