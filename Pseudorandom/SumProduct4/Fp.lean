/-
Part of the proof of (L1). In `F_p`, signed sums of products of a set `E` with
`|E| ≥ p^ε` cover the whole field after a number of steps that depends only on `ε`.
This replaces Lemma 1 of Bourgain (2005); we use the growth estimate `GUS` of lean-bourgain.
-/
import Mathlib
import Pseudorandom.Additive.Growth
import Pseudorandom.SumProduct4.Signed

open Finset
open scoped Pointwise

namespace SumProduct4

variable {p : ℕ} [Fact p.Prime]

/-- The number of terms after `j` growth steps. -/
def mSteps : ℕ → ℕ
  | 0 => 1
  | j + 1 => 6 * mSteps j ^ 2

lemma mSteps_pos : ∀ j, 0 < mSteps j
  | 0 => Nat.one_pos
  | j + 1 => by simp only [mSteps]; have := mSteps_pos j; positivity

lemma two_pow_le_mSteps : ∀ j, 2 ^ j ≤ mSteps j
  | 0 => le_rfl
  | j + 1 => by
    simp only [mSteps, pow_succ]
    have h := two_pow_le_mSteps j
    have h1 := mSteps_pos j
    nlinarith

lemma nsmul_SPg {R : Type*} [CommRing R] [DecidableEq R] (B : Finset R) (k m d : ℕ) :
    k • SPg B m d = SPg B (k * m) d := by
  unfold SPg; rw [mul_nsmul']

lemma growth_subset {R : Type*} [CommRing R] [DecidableEq R] (E T : Finset R) (m d : ℕ)
    (hT : T ⊆ SPg E m d) : 3 • T ^ 2 - 3 • T ^ 2 ⊆ SPg E (6 * m ^ 2) (2 * d) := by
  have h1 : T ^ 2 ⊆ SPg E (m * m) (d + d) := by
    rw [sq]; exact (mul_subset_mul hT hT).trans (SPg_mul E m m d d)
  have h2 : 3 • T ^ 2 ⊆ SPg E (3 * (m * m)) (d + d) := by
    rw [← nsmul_SPg]; exact nsmul_subset_nsmul' h1 3
  have h3 := (sub_subset_sub h2 h2).trans (SPg_sub_subset E _ _ _)
  convert h3 using 2 <;> ring

/-- The growth iteration: after `j` steps a set of size at least
`min (|E|^((3/2)^j)) (p/2)` lies in `SPg E (mSteps j) (2^j)`. -/
lemma growth_iter (hp : 4 ≤ p) (E : Finset (ZMod p)) (hE : (4 : ℝ) ≤ #E) : ∀ j : ℕ,
    ∃ T ⊆ SPg E (mSteps j) (2 ^ j), min ((#E : ℝ) ^ ((3 / 2 : ℝ) ^ j)) (p / 2) ≤ #T
  | 0 => ⟨E, by simpa [mSteps] using pow_subset_SPg E 1 le_rfl, by simp⟩
  | j + 1 => by
    obtain ⟨T, hT, hTc⟩ := growth_iter hp E hE j
    refine ⟨3 • T ^ 2 - 3 • T ^ 2, ?_, ?_⟩
    · have := growth_subset E T _ _ hT
      simpa [mSteps, pow_succ, mul_comm] using this
    · have hG := GUS p T
      have hG' : min ((#T : ℝ) ^ 2) p / 2 ≤ #(3 • T ^ 2 - 3 • T ^ 2) := by
        have : ((min (#T ^ 2) p / 2 : ℚ) : ℝ) ≤ ((#(3 • T ^ 2 - 3 • T ^ 2) : ℚ) : ℝ) := by
          exact_mod_cast hG
        push_cast at this
        simpa using this
      refine le_trans ?_ hG'
      set M := (#E : ℝ) ^ ((3 / 2 : ℝ) ^ j)
      have hM4 : 4 ≤ M := by
        calc (4 : ℝ) ≤ #E := hE
          _ = (#E : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ M := Real.rpow_le_rpow_of_exponent_le (by linarith)
                (one_le_pow₀ (by norm_num))
      have hM' : (#E : ℝ) ^ ((3 / 2 : ℝ) ^ (j + 1)) = M ^ (3 / 2 : ℝ) := by
        rw [pow_succ, Real.rpow_mul (by linarith)]
      rw [hM']
      have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
      have hT0 : 0 ≤ (#T : ℝ) := by positivity
      rcases le_or_gt M (p / 2) with hMp | hMp
      · -- `|T| ≥ M`
        have hTM : M ≤ #T := by rw [min_eq_left hMp] at hTc; exact hTc
        have key : M ^ (3 / 2 : ℝ) ≤ M ^ 2 / 2 := by
          have hsq : M ^ (3 / 2 : ℝ) = M * Real.sqrt M := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
              Real.rpow_one, Real.sqrt_eq_rpow]
          have hs : 2 ≤ Real.sqrt M := by
            rw [show (2 : ℝ) = Real.sqrt 4 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt hM4
          have hs2 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith)
          rw [hsq]; nlinarith
        rcases le_or_gt ((#T : ℝ) ^ 2) p with h2 | h2
        · rw [min_eq_left h2]
          calc min (M ^ (3 / 2 : ℝ)) (p / 2) ≤ M ^ (3 / 2 : ℝ) := min_le_left _ _
            _ ≤ M ^ 2 / 2 := key
            _ ≤ (#T : ℝ) ^ 2 / 2 := by gcongr
        · rw [min_eq_right h2.le]; exact min_le_right _ _
      · -- `|T| ≥ p/2`
        have hTp : (p : ℝ) / 2 ≤ #T := by rw [min_eq_right hMp.le] at hTc; exact hTc
        have h2 : (p : ℝ) ≤ (#T : ℝ) ^ 2 := by nlinarith
        rw [min_eq_right h2]; exact min_le_right _ _

/-- A set of more than half the elements of a finite additive group has difference set
equal to the whole group. -/
lemma sub_eq_univ_of_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset G) (h : Fintype.card G < 2 * #T) : T - T = univ := by
  refine eq_univ_of_forall fun x => ?_
  have hdisj : ¬ Disjoint T (T.image (· - x)) := by
    intro hd
    have := card_union_of_disjoint hd
    rw [card_image_of_injective _ (sub_left_injective)] at this
    have := card_le_univ (T ∪ T.image (· - x))
    omega
  obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.1 hdisj
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy'
  exact mem_sub.2 ⟨z, hz, z - x, hy, by abel⟩

/-- **Signed sum-product covers `F_p`.** If `4 ≤ |E|`, `p ≥ 5` and `p ≤ |E|^((3/2)^J)`, then
`SP E (2 · mSteps J) = F_p`. -/
theorem SP_eq_univ (hp : 5 ≤ p) (E : Finset (ZMod p)) (hE : (4 : ℝ) ≤ #E) (J : ℕ)
    (hJ : (p : ℝ) ≤ (#E : ℝ) ^ ((3 / 2 : ℝ) ^ J)) : SP E (2 * mSteps J) = univ := by
  obtain ⟨T, hT, hTc⟩ := growth_iter (by omega) E hE J
  have hTp : (p : ℝ) / 2 ≤ #T := by
    rw [min_eq_right (by linarith [show (0 : ℝ) ≤ p by positivity])] at hTc; exact hTc
  have hodd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd (Fact.out : p.Prime) with h | h
    · omega
    · exact h
  have hcard : Fintype.card (ZMod p) < 2 * #T := by
    rw [ZMod.card]
    have : (p : ℝ) ≤ 2 * #T := by linarith
    have h2 : p ≤ 2 * #T := by exact_mod_cast this
    omega
  have huniv := sub_eq_univ_of_card T hcard
  -- `univ ⊆ SPg E (2 mSteps J) (2^J)`
  have h1 : (univ : Finset (ZMod p)) ⊆ SPg E (2 * mSteps J) (2 ^ J) := by
    rw [← huniv]; exact (sub_subset_sub hT hT).trans (by
      have := SPg_sub_subset E (mSteps J) (mSteps J) (2 ^ J); rwa [← two_mul] at this)
  -- raise the degree with a nonzero element of `E`
  obtain ⟨e, he, he0⟩ : ∃ e ∈ E, e ≠ 0 := by
    by_contra h; push_neg at h
    have : E ⊆ {0} := fun x hx => mem_singleton.2 (h x hx)
    have := card_le_card this
    simp at this; linarith [show (#E : ℝ) ≤ 1 by exact_mod_cast this]
  have hd : 2 ^ J ≤ 2 * mSteps J := (two_pow_le_mSteps J).trans (by omega)
  refine eq_univ_of_forall fun x => ?_
  have hx : (e ^ (2 * mSteps J - 2 ^ J))⁻¹ * x ∈ SPg E (2 * mSteps J) (2 ^ J) := h1 (mem_univ _)
  have := pow_mul_SPg he (2 * mSteps J - 2 ^ J) _ _ hx
  rwa [Nat.sub_add_cancel hd, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ he0), one_mul] at this

end SumProduct4
