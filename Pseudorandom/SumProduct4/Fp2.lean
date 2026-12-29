/-
Part of the proof of (L1). Lemma 11.2.28 of Chattopadhyay's thesis (Bourgain 2005, Lemma 2),
for signed sums: if `B ⊆ F_p × F_p` has more than `p · N` elements and contains a unit,
then `SP B k = F_p × F_p` for every `k ≥ k₂`, where `k₂` depends only on how large `N` is
compared with `p`. As in Bourgain's proof we use two large fibres; we take differences inside
a fibre, so that one coordinate vanishes.
-/
import Mathlib
import Pseudorandom.SumProduct4.Fp

open Finset
open scoped Pointwise

namespace SumProduct4

section General
variable {R : Type*} [CommRing R] [DecidableEq R]

lemma pow_subset_SPg_pow (B Z : Finset R) (c : ℕ) (hZ : Z ⊆ SPg B c 1) :
    ∀ d, Z ^ d ⊆ SPg B (c ^ d) d
  | 0 => by
    rw [pow_zero, pow_zero]
    exact pow_subset_SPg B 0 le_rfl |>.trans' (by simp)
  | d + 1 => by
    rw [pow_succ, pow_succ, show d + 1 = d + 1 from rfl]
    exact (mul_subset_mul (pow_subset_SPg_pow B Z c hZ d) hZ).trans (SPg_mul B _ _ d 1)

lemma SPg_subset_of_subset (B Z : Finset R) (c : ℕ) (hZ : Z ⊆ SPg B c 1) (m d : ℕ) :
    SPg Z m d ⊆ SPg B (m * c ^ d) d := by
  have hD : Dg Z d ⊆ SPg B (c ^ d) d := by
    intro x hx
    simp only [Dg, mem_union, mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact pow_subset_SPg_pow B Z c hZ d hx
    · rw [← neg_SPg]; exact neg_subset_neg (pow_subset_SPg_pow B Z c hZ d) hx
    · exact zero_mem_SPg B _ _
  unfold SPg at *
  rw [mul_nsmul']
  exact nsmul_subset_nsmul' hD m

lemma SPg_mono_set {Z Z' : Finset R} (h : Z ⊆ Z') (m d : ℕ) : SPg Z m d ⊆ SPg Z' m d := by
  have hD : Dg Z d ⊆ Dg Z' d := by
    unfold Dg
    exact union_subset_union (union_subset_union (pow_subset_pow_left h)
      (neg_subset_neg (pow_subset_pow_left h))) Subset.rfl
  exact nsmul_subset_nsmul' hD m

lemma SPg_zero_set (m d : ℕ) (hd : 1 ≤ d) : SPg ({0} : Finset R) m d ⊆ {0} := by
  have : Dg ({0} : Finset R) d = {0} := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hd
    simp [Dg, singleton_pow]
  unfold SPg; rw [this]
  intro x hx
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih =>
    rw [succ_nsmul] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hx
    rw [mem_singleton.1 (ih ha), mem_singleton.1 hb, add_zero]; exact mem_singleton_self 0

/-- If `SPg B m d` is everything and `B` contains a unit, then so is `SP B k` for
`k ≥ m, d`. -/
lemma SP_eq_univ_of_SPg [Fintype R] (B : Finset R) {b : R} (hb : b ∈ B) (hu : IsUnit b)
    {m d k : ℕ} (h : SPg B m d = univ) (hm : m ≤ k) (hd : d ≤ k) : SP B k = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨u, rfl⟩ := hu
  have hx : (↑(u⁻¹ ^ (k - d)) : R) * x ∈ SPg B k d := SPg_mono d hm (by rw [h]; exact mem_univ _)
  have := pow_mul_SPg hb (k - d) k d hx
  rwa [Nat.sub_add_cancel hd, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← mul_pow, mul_inv_cancel, one_pow, Units.val_one, one_mul] at this

end General

variable {p : ℕ} [Fact p.Prime]

/-- The constant `k₂` of the lemma. -/
def kTwo (J : ℕ) : ℕ := 2 * (2 * mSteps J * 2 ^ (2 * mSteps J))

/-- A large fibre, differenced, gives `{0} × F_p` inside signed sums. -/
lemma snd_line_subset (hp : 5 ≤ p) (B : Finset (ZMod p × ZMod p)) (a : ZMod p)
    (hF : (4 : ℝ) ≤ #(B.filter fun z => z.1 = a)) (J : ℕ)
    (hJ : (p : ℝ) ≤ (#(B.filter fun z => z.1 = a) : ℝ) ^ ((3 / 2 : ℝ) ^ J)) (y : ZMod p) :
    ((0 : ZMod p), y) ∈ SPg B (2 * mSteps J * 2 ^ (2 * mSteps J)) (2 * mSteps J) := by
  set F := B.filter fun z => z.1 = a
  set Z := F - F
  set K := 2 * mSteps J
  have hZB : Z ⊆ SPg B 2 1 := by
    have h1 : F ⊆ SPg B 1 1 := (filter_subset _ _).trans (by
      simpa using pow_subset_SPg B 1 le_rfl)
    exact (sub_subset_sub h1 h1).trans (SPg_sub_subset B 1 1 1)
  have hZfst : Z.image (RingHom.fst _ _) ⊆ {0} := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.1 hz
    simp [(mem_filter.1 hu).2, (mem_filter.1 hv).2]
  -- the second coordinates of `Z` form `E - E`, `E` the fibre
  set E := F.image (RingHom.snd _ _)
  have hEcard : #E = #F := by
    refine card_image_of_injOn fun u hu v hv h => ?_
    exact Prod.ext ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm) h
  have hZsnd : Z.image (RingHom.snd _ _) = E - E := by
    simp only [Z, E]; exact image_image₂_distrib (map_sub (RingHom.snd _ _))
  have hEE : #E ≤ #(E - E) := by
    obtain ⟨e, he⟩ : E.Nonempty := by
      rw [← card_pos, hEcard]; exact_mod_cast (show (0 : ℝ) < #F by linarith)
    calc #E = #(E.image (· - e)) := (card_image_of_injective _ (sub_left_injective)).symm
      _ ≤ #(E - E) := card_le_card fun x hx => by
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hx; exact sub_mem_sub hw he
  have hEE' : (#F : ℝ) ≤ #(E - E) := by rw [← hEcard]; exact_mod_cast hEE
  have huniv := SP_eq_univ hp (E - E) (by linarith) J
    (hJ.trans (Real.rpow_le_rpow (by positivity) hEE' (by positivity)))
  -- an element of `SP Z K` with second coordinate `y`
  have hy : y ∈ (SPg Z K K).image (RingHom.snd _ _) := by
    rw [image_SPg, hZsnd]; unfold SP at huniv; rw [huniv]; exact mem_univ y
  obtain ⟨z, hz, hzy⟩ := mem_image.1 hy
  have hz1 : z.1 = 0 := by
    have : RingHom.fst _ _ z ∈ (SPg Z K K).image (RingHom.fst _ _) := mem_image_of_mem _ hz
    rw [image_SPg] at this
    have h2 := SPg_mono_set hZfst K K this
    exact mem_singleton.1 (SPg_zero_set K K (by have := mSteps_pos J; omega) h2)
  have : z = (0, y) := Prod.ext hz1 hzy
  rw [← this]
  have := SPg_subset_of_subset B Z 2 hZB K K hz
  exact this

/-- **Lemma 11.2.28 of Chattopadhyay's thesis** (Bourgain 2005, Lemma 2), for signed sums.
Let `p ≥ 5`, `N ≥ 4` with `p ≤ N^((3/2)^J)`, and let `B ⊆ F_p × F_p` contain a unit and have
at least `p · N` elements. Then `SP B k = F_p × F_p` for every `k ≥ kTwo J`. -/
theorem SP_Fp2_eq_univ (hp : 5 ≤ p) (B : Finset (ZMod p × ZMod p)) {b : ZMod p × ZMod p}
    (hb : b ∈ B) (hu : IsUnit b) (N : ℕ) (hN : 4 ≤ N) (hB : p * N ≤ #B) (J : ℕ)
    (hJ : (p : ℝ) ≤ (N : ℝ) ^ ((3 / 2 : ℝ) ^ J)) (k : ℕ) (hk : kTwo J ≤ k) : SP B k = univ := by
  set K := 2 * mSteps J
  set M := 2 * mSteps J * 2 ^ (2 * mSteps J)
  have hNJ : ∀ F : Finset (ZMod p × ZMod p), N ≤ #F →
      (4 : ℝ) ≤ #F ∧ (p : ℝ) ≤ (#F : ℝ) ^ ((3 / 2 : ℝ) ^ J) := fun F hF => by
    have hF' : (N : ℝ) ≤ #F := by exact_mod_cast hF
    exact ⟨by exact_mod_cast hN.trans hF,
      hJ.trans (Real.rpow_le_rpow (by positivity) hF' (by positivity))⟩
  -- a large fibre over the first coordinate
  obtain ⟨a, -, ha⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := Prod.fst) (s := B) (t := (univ : Finset (ZMod p))) (fun _ _ => mem_univ _)
    univ_nonempty (by simpa [ZMod.card] using hB)
  -- a large fibre over the second coordinate, through the swap
  set σ := RingEquiv.prodComm (R := ZMod p) (S := ZMod p)
  set B' := B.image σ.toRingHom
  have hB' : p * N ≤ #B' := by
    rw [card_image_of_injective _ (by exact σ.injective)]; exact hB
  obtain ⟨a', -, ha'⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := Prod.fst) (s := B') (t := (univ : Finset (ZMod p))) (fun _ _ => mem_univ _)
    univ_nonempty (by simpa [ZMod.card] using hB')
  have hall : SPg B (M + M) K = univ := by
    refine eq_univ_of_forall fun z => ?_
    have h1 : ((0 : ZMod p), z.2) ∈ SPg B M K := by
      obtain ⟨h4, hJ'⟩ := hNJ _ ha
      exact snd_line_subset hp B a h4 J hJ' z.2
    have h2 : ((0 : ZMod p), z.1) ∈ SPg B' M K := by
      obtain ⟨h4, hJ'⟩ := hNJ _ ha'
      exact snd_line_subset hp B' a' h4 J hJ' z.1
    have h2' : (z.1, (0 : ZMod p)) ∈ SPg B M K := by
      have := mem_image_of_mem σ.symm.toRingHom h2
      rw [image_SPg, image_image] at this
      have e : B.image (σ.symm.toRingHom ∘ σ.toRingHom) = B := by
        rw [show (σ.symm.toRingHom ∘ σ.toRingHom) = id from funext fun x => by simp]
        exact image_id
      rw [e] at this
      exact this
    rw [← SPg_add]
    exact mem_add.2 ⟨_, h2', _, h1, by simp⟩
  have hMK : K ≤ M + M := by
    have : K ≤ M := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hk' : M + M ≤ k := by rw [← two_mul]; exact hk
  exact SP_eq_univ_of_SPg B hb hu hall hk' (hMK.trans hk')

end SumProduct4
