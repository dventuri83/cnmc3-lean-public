-- Ported from lean-bourgain (Daniel Weber, Apache-2.0), https://github.com/Command-Master/lean-bourgain
import Mathlib
import Pseudorandom.Compat

set_option exponentiation.threshold 2000

open NNRat Classical Real BigOperators Finset Pointwise
open scoped Combinatorics.Additive

variable {α : Type*} [Fintype α] [DecidableEq α]
  (A B C : Finset α)

lemma sub_le_add [AddCommGroup α] : (A - B).card ≤ ((A + B).card^3 / (A.card * B.card) : ℚ) := by
  by_cases A.Nonempty
  by_cases B.card ≠ 0
  calc ((A - B).card : ℚ≥0)
    _ = ((A - B).card * B.card) / B.card := by field_simp
    _ ≤ ((A + B).card * (B + B).card) / B.card := by
      gcongr ?a / _
      norm_cast
      apply ruzsa_triangle_inequality_sub_add_add
    _ = ((A + B).card * (2 • B).card) / B.card := by rw [two_smul]
    _ ≤ ((A + B).card * (((A+B).card / A.card)^2 * A.card)) / B.card := by
        gcongr
        apply pluennecke_ruzsa_inequality_nsmul_add
        assumption
    _ = (A + B).card^3 / (A.card * B.card) := by field_simp
  · simp_all
  · simp_all

lemma card_of_inv [GroupWithZero α] (a : α) (h : a ≠ 0) : (a • A).card = A.card := by
  rw [Finset.smul_finset_def, card_image_of_injective _ (MulAction.injective₀ h)]


lemma neg_inter_distrib [InvolutiveNeg α] : (-A ∩ -B) = -(A ∩ B) := by
  ext x
  simp

lemma add_smul_subset_smul_add_smul [CommSemiring α] (a b : α) : (a + b) • A ⊆ a • A + b • A := by
  rw [subset_iff]
  intro x hx
  rw [mem_smul_finset] at hx
  have ⟨y, hy, hx⟩ := hx
  rw [add_smul] at hx
  rw [← hx]
  simp only [add_mem_add, smul_mem_smul_finset, hy]

lemma sub_smul_subset_smul_sub_smul [CommRing α] (a b : α) : (a - b) • A ⊆ a • A - b • A := by
  rw [subset_iff]
  intro x hx
  rw [mem_smul_finset] at hx
  have ⟨y, hy, hx⟩ := hx
  rw [sub_smul] at hx
  rw [← hx]
  simp only [sub_mem_sub, smul_mem_smul_finset, hy]

lemma add_of_large_intersection [AddCommGroup α] (h : (A ∩ C).Nonempty) : (B+C).card ≤ ((B + A).card * (C+C).card / (A ∩ C).card : ℚ) := by
  calc
    ((B+C).card : ℚ≥0) = (B+C).card * (A ∩ C).card / (A ∩ C).card := by field_simp
    _ ≤ ((B + (A ∩ C)).card * ((A ∩ C) + C).card) / (A ∩ C).card := by
      gcongr ?a / _
      norm_cast
      apply ruzsa_triangle_inequality_add_add_add
    _ ≤ ((B + A).card * (C + C).card) / (A ∩ C).card := by
      gcongr
      · exact inter_subset_left
      · exact inter_subset_right

lemma triple_add [AddCommGroup α] :
    (A + B + C).card ≤ ((C + A).card * (A+B).card^8 / (A.card^6 * B.card^2) : ℚ) := by
  by_cases hA : A.Nonempty
  by_cases hB : B.Nonempty
  have ⟨u, hu1, hu2⟩ := exists_subset_add_sub A hB
  have ⟨v, hv⟩ := hB
  have int_add : (A + {v}) ∩ (A + B) = (A + {v}) := by
    rw [inter_eq_left]
    apply add_subset_add_left
    simp [hv]
  calc
    ((A + B + C).card : ℚ≥0) = (C + (A + B)).card := by abel_nf
    _ ≤ (C + (A + {v})).card * ((A + B) + (A + B)).card / ((A + {v}) ∩ (A + B)).card := by
      apply add_of_large_intersection
      suffices (A + {v}) ∩ (A + B) = (A + {v}) by simp [this, hA]
      assumption
    _ = (C + A).card * ((A + B) + (A + B)).card / A.card := by
      congr 2
      norm_cast
      rw [←add_assoc]
      simp
      rw [int_add]
      simp
    _ ≤ (C + A).card * (((u + B - B) + B) + ((u + B - B) + B)).card / A.card := by
      gcongr
    _ = (C + A).card * ((u + u) + (4 • B - 2 • B)).card / A.card := by
      congr 4
      repeat rw [sub_eq_add_neg]
      rw [←neg_nsmul]
      generalize -B = C
      abel_nf
    _ ≤ (C + A).card * ((u + u).card * (4 • B - 2 • B).card) / A.card := by
      gcongr
      norm_cast
      apply card_add_le
    _ ≤ (C + A).card * (u.card^2 * (4 • B - 2 • B).card) / A.card := by
      gcongr
      norm_cast
      rw [sq]
      apply card_add_le
    _ ≤ (C + A).card * (((A+B).card / B.card)^2 * (((A+B).card / A.card)^(4+2) * A.card)) / A.card := by
      gcongr
      rw [le_div_iff₀]
      norm_cast
      norm_cast
      apply Finset.Nonempty.card_pos hB
      apply pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add
      assumption
    _ = (C + A).card * (A+B).card^8 / (A.card^6 * B.card^2) := by
      have h1 : (A.card : ℚ≥0) ≠ 0 := by simpa using hA.ne_empty
      have h2 : (B.card : ℚ≥0) ≠ 0 := by simpa using hB.ne_empty
      rw [show (4 : ℕ) + 2 = 6 from rfl, div_pow, div_pow]
      field_simp
  · simp_all
  · simp_all

lemma additive_mul_eq [Field α] (C : α) (h : C ≠ 0) : E[A, C • A] = ((((A ×ˢ A) ×ˢ A ×ˢ A)).filter
    fun x : (α × α) × α × α => x.1.1 + C * x.1.2 = x.2.1 + C * x.2.2).card := calc
  _ = (((A ×ˢ A) ×ˢ (C • A) ×ˢ (C • A)).filter
      fun x : (α × α) × α × α => x.1.1 + x.2.1 = x.1.2 + x.2.2).card := rfl
  _ = ((((A ×ˢ A) ×ˢ A ×ˢ A)).filter
      fun x : (α × α) × α × α => x.1.1 + C • x.2.1 = x.1.2 + C • x.2.2).card := by
    norm_cast
    apply Eq.symm
    apply card_congr (fun ⟨x1, x2⟩ _ => ⟨x1, C • x2⟩)
    · intros a ha
      simp only [smul_eq_mul, filter_congr_decidable, mem_filter, mem_product] at ha
      simp only [mem_filter, mem_product, ha, and_self, Prod.smul_fst, smul_eq_mul,
        Prod.smul_snd, true_and, and_true]
      constructor <;> (apply smul_mem_smul_finset; simp only [ha])
    · rintro ⟨a1, a2⟩ ⟨c1, c2⟩ ha hc hac
      simp only [Prod.mk.injEq] at hac
      obtain ⟨rfl, h2⟩ := hac
      have := congrArg (C⁻¹ • ·) h2
      simp only [smul_smul, inv_mul_cancel₀ h, one_smul] at this
      rw [this]
    · intros a ha
      exists ⟨a.1, C⁻¹ • a.2⟩
      simp only [inv_div, smul_eq_mul, filter_congr_decidable, mem_filter, mem_product,
        Prod.smul_fst, Prod.smul_snd, exists_prop]
      simp only [mem_filter, mem_product] at ha
      repeat constructor
      · exact ha.1.1.1
      · exact ha.1.1.2
      constructor
      · have := ha.1.2.1
        rw [mem_smul_finset] at this
        obtain ⟨y, hy, hY⟩ := this
        rw [← hY, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
        exact hy
      · have := ha.1.2.2
        rw [mem_smul_finset] at this
        obtain ⟨y, hy, hY⟩ := this
        rw [← hY, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
        exact hy
      · rw [←mul_assoc]
        field_simp
        rw [ha.2]
      · rw [←smul_assoc, smul_eq_mul, mul_inv_cancel₀ h, one_smul]
  _ = ((((A ×ˢ A) ×ˢ A ×ˢ A)).filter
      fun x : (α × α) × α × α => x.1.1 + C * x.1.2 = x.2.1 + C * x.2.2).card := by
    norm_cast
    apply card_congr (fun ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ _ => ⟨⟨a1, a3⟩, ⟨a2, a4⟩⟩)
    · intros a ha
      simp at ha
      simp [ha]
    · intros _ _ _ _ h
      simp at h
      rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
      simp [h]
    · intros a ha
      exists ((a.1.1, a.2.1), (a.1.2, a.2.2))
      simp at ha
      simp [ha]
