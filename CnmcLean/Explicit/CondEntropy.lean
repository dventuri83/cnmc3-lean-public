/-
# Conditioning on a function (Lemma A.2)

`mass p φ u = Pr[φ(X) = u]` and `condLaw p φ u` is the law of `X` given `φ(X) = u`, for `X` with
law `p`. (If the condition has probability `0`, then `condLaw` is `0`.)
-/
import CnmcLean.Explicit.Extractor

open Finset

namespace Cnmc

namespace Explicit

variable {Q U : Type*} [Fintype Q] [DecidableEq U]

/-- `Pr[φ(X) = u]`. -/
noncomputable def mass (p : Q → ℝ) (φ : Q → U) (u : U) : ℝ := ∑ x, if φ x = u then p x else 0

/-- `Pr[X = x ∣ φ(X) = u]`. -/
noncomputable def condLaw (p : Q → ℝ) (φ : Q → U) (u : U) (x : Q) : ℝ :=
  if φ x = u then p x / mass p φ u else 0

lemma mass_nonneg {p : Q → ℝ} (hp : ∀ x, 0 ≤ p x) (φ : Q → U) (u : U) : 0 ≤ mass p φ u :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hp]

lemma condLaw_nonneg {p : Q → ℝ} (hp : ∀ x, 0 ≤ p x) (φ : Q → U) (u : U) (x : Q) :
    0 ≤ condLaw p φ u x := by
  unfold condLaw
  split_ifs
  · exact div_nonneg (hp x) (mass_nonneg hp φ u)
  · exact le_rfl

/-- `Pr[φ(X) = u] · Pr[X = x ∣ φ(X) = u] = Pr[X = x, φ(X) = u]`. -/
lemma mass_mul_condLaw {p : Q → ℝ} (hp : ∀ x, 0 ≤ p x) (φ : Q → U) (u : U) (x : Q) :
    mass p φ u * condLaw p φ u x = if φ x = u then p x else 0 := by
  unfold condLaw
  split_ifs with h
  · by_cases hm : mass p φ u = 0
    · have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by split_ifs <;> simp [hp])).1 hm x
        (Finset.mem_univ x)
      rw [ite_eq_left h] at this
      rw [this, hm, zero_mul]
    · field_simp
  · rw [mul_zero]

lemma sum_condLaw {p : Q → ℝ} {φ : Q → U} {u : U} (h : 0 < mass p φ u) :
    ∑ x, condLaw p φ u x = 1 := by
  have : ∀ x, condLaw p φ u x = (if φ x = u then p x else 0) / mass p φ u := fun x => by
    unfold condLaw; split_ifs <;> simp
  simp_rw [this]
  rw [← Finset.sum_div]
  exact div_self h.ne'

/-- `E[F(φ(X))] = ∑_u Pr[φ(X) = u] F(u)`. -/
lemma sum_mass [Fintype U] (p : Q → ℝ) (φ : Q → U) (F : U → ℝ) :
    ∑ u, mass p φ u * F u = ∑ x, p x * F (φ x) := by
  simp_rw [mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ite_mul]

/-- The law of total probability. -/
lemma sum_cond [Fintype U] {p : Q → ℝ} (hp : ∀ x, 0 ≤ p x) (φ : Q → U) (F : U → Q → ℝ) :
    ∑ x, p x * F (φ x) x = ∑ u, mass p φ u * ∑ x, condLaw p φ u x * F u x := by
  simp_rw [Finset.mul_sum, ← mul_assoc, mass_mul_condLaw hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ite_mul]

/-- The law of `φ(X)`. -/
noncomputable def FinDist.law [Fintype U] (X : FinDist Q) (φ : Q → U) : FinDist U where
  prob := mass X.prob φ
  nonneg := mass_nonneg X.nonneg φ
  sum_one := by simpa [X.sum_one] using sum_mass X.prob φ fun _ => 1

/-- The random variable `X ∣ φ(X) = u`. -/
noncomputable def FinDist.cond (X : FinDist Q) (φ : Q → U) (u : U) (h : 0 < mass X.prob φ u) :
    FinDist Q where
  prob := condLaw X.prob φ u
  nonneg := condLaw_nonneg X.nonneg φ u
  sum_one := sum_condLaw h

/-- The first fact before Lemma A.2: if at most `2^c` values of `X` have the same image under `f`,
then `H_∞(f(X)) ≥ H_∞(X) - c`. -/
lemma mass_le_of_fiber {X : FinDist Q} {k c : ℝ} (hX : HasMinEntropy X k) (f : Q → U)
    (hf : ∀ b, ((univ.filter fun x => f x = b).card : ℝ) ≤ 2 ^ c) (b : U) :
    mass X.prob f b ≤ (2 : ℝ) ^ (-(k - c)) := by
  calc _ = ∑ x ∈ univ.filter fun x => f x = b, X.prob x := (Finset.sum_filter _ _).symm
    _ ≤ (univ.filter fun x => f x = b).card • (2 : ℝ) ^ (-k) :=
        Finset.sum_le_card_nsmul _ _ _ fun x _ => hX x
    _ ≤ 2 ^ c * (2 : ℝ) ^ (-k) := by
        rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hf b) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- The value `u` of `φ(X)` is *bad*: `Pr[φ(X) = u] > 0` and `H_∞(X ∣ φ(X) = u) < k'`. -/
def IsBad (p : Q → ℝ) (φ : Q → U) (k' : ℝ) (u : U) : Prop :=
  0 < mass p φ u ∧ ∃ x, (2 : ℝ) ^ (-k') < condLaw p φ u x

lemma hasMinEntropy_cond {X : FinDist Q} {φ : Q → U} {k' : ℝ} {u : U} (h : 0 < mass X.prob φ u)
    (hu : ¬ IsBad X.prob φ k' u) : HasMinEntropy (X.cond φ u h) k' := fun x => by
  by_contra hx
  exact hu ⟨h, x, not_le.1 hx⟩

open Classical in
/-- **Lemma A.2**: let `H_∞(X) ≥ k`, let `φ` have at most `2^b` values, and let `ε > 0`. Then
`Pr[φ(X) is bad] ≤ ε`, where bad means `H_∞(X ∣ φ(X) = u) < k - b - log(1/ε)`. -/
theorem prob_bad_le [Fintype U] {X : FinDist Q} {k b ε : ℝ} (hX : HasMinEntropy X k) (φ : Q → U)
    (hb : ((univ.image φ).card : ℝ) ≤ 2 ^ b) (hε : 0 < ε) :
    ∑ u, mass X.prob φ u * (if IsBad X.prob φ (k - b - Real.logb 2 (1 / ε)) u then (1 : ℝ) else 0)
      ≤ ε := by
  -- a bad value has probability at most `ε 2^{-b}`
  have hbad : ∀ u, IsBad X.prob φ (k - b - Real.logb 2 (1 / ε)) u →
      mass X.prob φ u ≤ ε * 2 ^ (-b) := by
    rintro u ⟨hu, x, hx⟩
    have hk' : (2 : ℝ) ^ (-(k - b - Real.logb 2 (1 / ε))) * (ε * 2 ^ (-b)) = 2 ^ (-k) := by
      have : (2 : ℝ) ^ Real.logb 2 (1 / ε) = 1 / ε :=
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      rw [show -(k - b - Real.logb 2 (1 / ε)) = -k + b + Real.logb 2 (1 / ε) by ring,
        Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), this, Real.rpow_neg (by norm_num) b]
      field_simp
    have h1 : mass X.prob φ u * condLaw X.prob φ u x ≤ 2 ^ (-k) := by
      rw [mass_mul_condLaw X.nonneg]
      split_ifs
      · exact hX x
      · positivity
    have h2 : (0 : ℝ) < 2 ^ (-(k - b - Real.logb 2 (1 / ε))) := by positivity
    have h3 := (mul_le_mul_of_nonneg_left hx.le hu.le).trans h1
    rw [← hk', mul_comm] at h3
    exact le_of_mul_le_mul_left h3 h2
  -- and there are at most `2^b` values
  have h0 : ∀ u, u ∉ univ.image φ → mass X.prob φ u = 0 := fun u hu =>
    Finset.sum_eq_zero fun x _ => by
      rw [ite_eq_right]; rintro rfl; exact hu (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  calc _ = ∑ u ∈ univ.image φ, mass X.prob φ u *
          (if IsBad X.prob φ (k - b - Real.logb 2 (1 / ε)) u then (1 : ℝ) else 0) :=
        (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by rw [h0 u hu, zero_mul]).symm
    _ ≤ (univ.image φ).card • (ε * 2 ^ (-b)) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun u _ => ?_
        split_ifs with hu
        · rw [mul_one]; exact hbad u hu
        · rw [mul_zero]; positivity
    _ ≤ 2 ^ b * (ε * 2 ^ (-b)) := by
        rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ε := by
        rw [Real.rpow_neg (by norm_num)]; field_simp

end Explicit

end Cnmc
