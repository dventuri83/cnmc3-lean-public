-- Ported from lean-bourgain (Daniel Weber, Apache-2.0), https://github.com/Command-Master/lean-bourgain
import Mathlib
import Pseudorandom.Compat
import Pseudorandom.PMF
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

open Classical Finset BigOperators

attribute [local simp] Set.Finite.bddAbove Set.finite_range card_univ

attribute [local aesop unsafe 20% apply] le_of_lt

variable
   {α : Type*} [Nonempty α] [Fintype α]
   {β : Type*} [Nonempty β] [Fintype β]
   (a b : FinPMF α)

-- Definition of statistical distance
noncomputable def SD : ℝ :=
  ∑ x, |1 / 2 * (a x - b x)|

omit [Nonempty α] in
lemma SD_eq_half_L1 : SD a b = 1/2 * ‖⇑a - ⇑b‖_[1] := by
  unfold SD
  rw [dL1Norm_eq_sum_norm, mul_sum]
  apply sum_congr
  rfl
  intro x _
  rw [abs_mul]
  simp

omit [Nonempty α] [Nonempty β] in
theorem SD_linear_combination_le (a : FinPMF α) (f : α → FinPMF β) (b : FinPMF β) :
    SD (a.linear_combination f) b ≤ ∑ x, a x * SD (f x) b := by
  unfold FinPMF.linear_combination SD
  simp only [FinPMF.val_apply, mul_sum]
  calc ∑ x, |1/2 * (∑ y, a y * (f y) x - b x)|
    _ = ∑ x, |1/2 * (∑ y, a y * (f y) x - 1 * b x)| := by simp
    _ = ∑ x, |1/2 * (∑ y, a y * (f y) x - (∑ y, a y) * b x)| := by simp
    _ = ∑ x, |1/2 * (∑ y, a y * (f y) x - ∑ y, a y * b x)| := by simp [-FinPMF.sum_coe, sum_mul]
    _ = ∑ x, |1/2 * (∑ y, (a y * (f y) x - a y * b x))| := by simp
    _ = ∑ x, |1/2 * (∑ y, a y * ((f y) x - b x))| := by rcongr; ring
    _ = ∑ x, |∑ y, 1/2 * a y * ((f y) x - b x)| := by simp [mul_sum, mul_assoc]
    _ ≤ ∑ x, ∑ y, |1/2 * a y * ((f y) x - b x)| := by gcongr; apply abs_sum_le_sum_abs
    _ = ∑ x, ∑ y, a y * |1/2 * ((f y) x - b x)| := by
      rcongr x y
      have := (abs_eq_self (a := a y)).mpr (by simp)
      conv =>
        rhs
        rw [← this, ← abs_mul]
      ring_nf
    _ = ∑ y, ∑ x, a y * |1/2 * ((f y) x - b x)| := by rw [sum_comm]

-- A simple lemma about absolute value.
lemma abs_ite_ge (x : ℝ) : |x| = if x ≥ 0 then x else -x := by aesop

-- A proof of equivalence of an alternative definiton for statistical distance.
theorem SD_eq_sup_sum_diff : SD a b = ⨆ S : (Finset α) , (∑ x ∈ S, (a x - b x)) := by
  let best_set := Finset.univ.filter (fun x : α => a x - b x ≥ 0)
  let maxv := ∑ x ∈ best_set, (a x - b x)
  have h : ⨆ S : (Finset α) , (∑ x ∈ S, (a x - b x)) = maxv := by
    apply le_antisymm
    · apply ciSup_le
      intro w
      let cond := (fun x : α => a x - b x ≥ 0)
      calc ∑ x ∈ w, (a x - b x)
        _ = _ := by
          have := sum_union (f := fun x => a x - b x) (disjoint_filter_filter_not w w cond)
          rewrite [filter_union_filter_not_eq] at this
          exact this
        _ ≤ ∑ x ∈ w.filter cond, (a x - b x) := by
          simp [-sum_sub_distrib]
          apply sum_nonpos
          aesop
        _ ≤ maxv := by
          apply sum_le_sum_of_subset_of_nonneg
          · apply filter_subset_filter
            simp
          · aesop
    · apply le_ciSup (f := fun S => ∑ x ∈ S, (a x - b x))
      simp
  rw [h]
  clear h
  calc SD a b
    _ = ∑ x ∈ best_set, 1/2*(a x - b x) -
        ∑ x ∈ best_setᶜ, 1/2*(a x - b x) := by
          simp [SD, abs_ite_ge, sum_ite, best_set]
          rw [sub_eq_add_neg, ← sum_neg_distrib]
          congr 1
          apply sum_congr rfl
          intros
          ring
    _ = 1/2 * ∑ x ∈ best_set, a x - 1/2 * ∑ x ∈ best_set, b x
        - 1/2* ∑ x ∈ best_setᶜ, a x + 1/2* ∑ x ∈ best_setᶜ, b x := by simp [←mul_sum]; ring
    _ = 1/2 * ∑ x ∈ best_set, a x - 1/2 * ∑ x ∈ best_set, b x
        - 1/2* (∑ x, a x - ∑ x ∈ best_set, a x)
        + 1/2* (∑ x, b x - ∑ x ∈ best_set, b x) := by repeat rw [←sum_compl_add_sum best_set]; ring_nf
    _ = 1/2 * ∑ x ∈ best_set, a x - 1/2 * ∑ x ∈ best_set, b x
        - 1/2* (1 - ∑ x ∈ best_set, a x)
        + 1/2* (1 - ∑ x ∈ best_set, b x) := by simp
    _ = ∑ x ∈ best_set, a x - ∑ x ∈ best_set, b x := by ring
    _ = maxv := by simp [maxv]

-- A useful consequence of the previous theorem.
lemma prb_le_prb_add_sd (t : Finset α) : ∑ x ∈ t, a x ≤ ∑ x ∈ t, b x + SD a b := by
  have : SD a b ≥ ∑ x ∈ t, (a x - b x) := by calc
    SD a b = _ := SD_eq_sup_sum_diff ..
    _ ≥ ∑ x ∈ t, (a x - b x) := by apply le_ciSup (f := fun S => ∑ x ∈ S, (a x - b x)); simp
  simp_all
  linarith
