/-
Part of the proof of (L1). Signed sums of products.

For a finite subset `B` of a commutative ring, `SPg B m d` is the set of sums of `m` terms,
each equal to `0`, `b` or `-b` with `b` a product of `d` elements of `B`.
`SP B k = SPg B k k` plays the role of the set `k B^k` of Bourgain (2005) and of
Chattopadhyay's thesis (2016); it contains `k B^k` and is closed under negation.
-/
import Mathlib

open Finset
open scoped Pointwise

namespace SumProduct4

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- `B^d ∪ -B^d ∪ {0}`. -/
def Dg (B : Finset R) (d : ℕ) : Finset R := B ^ d ∪ -B ^ d ∪ {0}

/-- Sums of `m` elements of `Dg B d`. -/
def SPg (B : Finset R) (m d : ℕ) : Finset R := m • Dg B d

/-- The set `SP B k = SPg B k k`. -/
abbrev SP (B : Finset R) (k : ℕ) : Finset R := SPg B k k

lemma zero_mem_Dg (B : Finset R) (d : ℕ) : (0 : R) ∈ Dg B d := by simp [Dg]

lemma pow_subset_Dg (B : Finset R) (d : ℕ) : B ^ d ⊆ Dg B d := by
  unfold Dg; exact subset_union_left.trans subset_union_left

lemma neg_Dg (B : Finset R) (d : ℕ) : -Dg B d = Dg B d := by
  ext x; simp only [Dg, mem_neg', mem_union, mem_singleton, neg_eq_zero, neg_neg]; tauto

lemma zero_mem_SPg (B : Finset R) (m d : ℕ) : (0 : R) ∈ SPg B m d := by
  unfold SPg
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul]; exact mem_add.2 ⟨0, ih, 0, zero_mem_Dg B d, add_zero 0⟩

lemma neg_SPg (B : Finset R) (m d : ℕ) : -SPg B m d = SPg B m d := by
  unfold SPg; rw [← neg_nsmul, neg_Dg]

lemma neg_mem_SPg {B : Finset R} {m d : ℕ} {x : R} (hx : x ∈ SPg B m d) : -x ∈ SPg B m d := by
  rw [← neg_SPg]; exact neg_mem_neg hx

lemma SPg_add (B : Finset R) (m m' d : ℕ) : SPg B m d + SPg B m' d = SPg B (m + m') d := by
  unfold SPg; rw [add_nsmul]

lemma SPg_sub_subset (B : Finset R) (m m' d : ℕ) : SPg B m d - SPg B m' d ⊆ SPg B (m + m') d := by
  rw [sub_eq_add_neg, neg_SPg, SPg_add]

lemma SPg_mono {B : Finset R} {m m' : ℕ} (d : ℕ) (h : m ≤ m') : SPg B m d ⊆ SPg B m' d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  intro x hx
  rw [← SPg_add]
  exact mem_add.2 ⟨x, hx, 0, zero_mem_SPg B j d, add_zero x⟩

lemma Dg_one_subset_SPg (B : Finset R) {m : ℕ} (d : ℕ) (hm : 1 ≤ m) : Dg B d ⊆ SPg B m d := by
  have : Dg B d = SPg B 1 d := by simp [SPg]
  rw [this]; exact SPg_mono d hm

lemma pow_subset_SPg (B : Finset R) {m : ℕ} (d : ℕ) (hm : 1 ≤ m) : B ^ d ⊆ SPg B m d :=
  (pow_subset_Dg B d).trans (Dg_one_subset_SPg B d hm)

lemma Dg_mul (B : Finset R) (d d' : ℕ) : Dg B d * Dg B d' ⊆ Dg B (d + d') := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.1 hx
  simp only [Dg, mem_union, mem_neg', mem_singleton] at hy hz ⊢
  have hm : ∀ a ∈ B ^ d, ∀ b ∈ B ^ d', a * b ∈ B ^ (d + d') := fun a ha b hb => by
    rw [pow_add]; exact mul_mem_mul ha hb
  rcases hy with (hy | hy) | rfl <;> rcases hz with (hz | hz) | rfl
  · exact Or.inl (Or.inl (hm _ hy _ hz))
  · exact Or.inl (Or.inr (by rw [neg_mul_eq_mul_neg]; exact hm _ hy _ hz))
  · simp
  · exact Or.inl (Or.inr (by rw [neg_mul_eq_neg_mul]; exact hm _ hy _ hz))
  · exact Or.inl (Or.inl (by rw [← neg_mul_neg]; exact hm _ hy _ hz))
  · simp
  · simp
  · simp
  · simp

lemma nsmul_mul_subset (s t : Finset R) : ∀ m : ℕ, (m • s) * t ⊆ m • (s * t)
  | 0 => by
    intro x hx
    rw [zero_nsmul] at hx ⊢
    obtain ⟨a, ha, b, -, rfl⟩ := mem_mul.1 hx
    rw [mem_zero] at ha ⊢; rw [ha, zero_mul]
  | m + 1 => by
    rw [succ_nsmul, succ_nsmul]
    exact Subset.trans (add_mul_subset _ _ _) (add_subset_add (nsmul_mul_subset s t m) Subset.rfl)

lemma mul_nsmul_subset (s t : Finset R) : ∀ m : ℕ, s * (m • t) ⊆ m • (s * t)
  | 0 => by
    intro x hx
    rw [zero_nsmul] at hx ⊢
    obtain ⟨a, -, b, hb, rfl⟩ := mem_mul.1 hx
    rw [mem_zero] at hb ⊢; rw [hb, mul_zero]
  | m + 1 => by
    rw [succ_nsmul, succ_nsmul]
    exact Subset.trans (mul_add_subset _ _ _) (add_subset_add (mul_nsmul_subset s t m) Subset.rfl)

lemma nsmul_subset_nsmul' {s t : Finset R} (h : s ⊆ t) : ∀ m : ℕ, m • s ⊆ m • t
  | 0 => Subset.rfl
  | m + 1 => by rw [succ_nsmul, succ_nsmul]; exact add_subset_add (nsmul_subset_nsmul' h m) h

lemma SPg_mul (B : Finset R) (m m' d d' : ℕ) :
    SPg B m d * SPg B m' d' ⊆ SPg B (m * m') (d + d') := by
  unfold SPg
  calc (m • Dg B d) * (m' • Dg B d') ⊆ m • (Dg B d * (m' • Dg B d')) := nsmul_mul_subset _ _ m
    _ ⊆ m • (m' • (Dg B d * Dg B d')) := nsmul_subset_nsmul' (mul_nsmul_subset _ _ m') m
    _ = (m * m') • (Dg B d * Dg B d') := by rw [mul_nsmul']
    _ ⊆ (m * m') • Dg B (d + d') := nsmul_subset_nsmul' (Dg_mul B d d') _

/-- Raising the degree: `b^j · SPg B m d ⊆ SPg B m (j + d)` for `b ∈ B`. -/
lemma pow_mul_SPg {B : Finset R} {b : R} (hb : b ∈ B) (j m d : ℕ) {x : R}
    (hx : x ∈ SPg B m d) : b ^ j * x ∈ SPg B m (j + d) := by
  have h1 : b ^ j ∈ SPg B 1 j := pow_subset_SPg B j le_rfl (pow_mem_pow hb)
  have := SPg_mul B 1 m j d (mul_mem_mul h1 hx)
  rwa [one_mul] at this

lemma image_SPg {S : Type*} [CommRing S] [DecidableEq S] (f : R →+* S) (B : Finset R) (m d : ℕ) :
    (SPg B m d).image f = SPg (B.image f) m d := by
  unfold SPg Dg
  rw [image_nsmul f, image_union, image_union, image_neg f, image_pow f, image_singleton, map_zero]

end SumProduct4
