/-
# Two counting tools (Section 3.2)

The proofs are those of Appendix B.1.
-/
import CnmcLean.Skeleton.Lifting

open Finset

namespace Cnmc

variable {t : ℕ} {Q M : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]

namespace Decoder

variable (C : Decoder t Q M)

lemma sum_labCount {Y : Finset (Word t Q)} (hY : Y ⊆ C.valid) :
    ∑ m, (C.labCount Y m : ℝ) = Y.card := by
  unfold labCount
  rw [← Nat.cast_sum, ← Finset.card_biUnion]
  · congr 2
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨m, hc, -⟩
      exact hc
    · intro hc
      obtain ⟨m, hm⟩ := C.mem_valid.1 (hY hc)
      exact ⟨m, hc, hm⟩
  · intro m _ m' _ hmm'
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro c _ h1 h2
    exact hmm' (Option.some_injective _ (h1.symm.trans h2))

/-- Definition 3.5: the imbalance `imb(Y) = ½ ∑_μ ||Y ∩ Γ_μ| − |Y|/|ℳ||` of a set `Y ⊆ Γ`. -/
noncomputable def imb (Y : Finset (Word t Q)) : ℝ :=
  (1 / 2) * ∑ m : M, |(C.labCount Y m : ℝ) - Y.card / Fintype.card M|

/-- `imb(Y) = |Y| · SD(M|_{C ∈ Y}; U)` for a nonempty `Y`. -/
lemma card_mul_empSD {Y : Finset (Word t Q)} (hne : Y.Nonempty) :
    Y.card * C.empSD Y = C.imb Y := by
  have hn : (0 : ℝ) < Y.card := by exact_mod_cast hne.card_pos
  have hm : ∀ m : M, |(C.labCount Y m : ℝ) - Y.card / Fintype.card M|
      = Y.card * |(C.labCount Y m : ℝ) / Y.card - 1 / Fintype.card M| := by
    intro m
    rw [show (C.labCount Y m : ℝ) - Y.card / Fintype.card M
        = Y.card * ((C.labCount Y m : ℝ) / Y.card - 1 / Fintype.card M) by field_simp,
      abs_mul, abs_of_pos hn]
  unfold imb empSD
  rw [Finset.sum_congr rfl fun m _ => hm m, ← Finset.mul_sum]
  ring

/-- Lemma 3.6, the first part: `imb(Y) ≤ |Y|` for `Y ⊆ Γ`. -/
lemma imb_le_card {Y : Finset (Word t Q)} (hY : Y ⊆ C.valid) : C.imb Y ≤ Y.card := by
  have h : ∑ m : M, |(C.labCount Y m : ℝ) - Y.card / Fintype.card M| ≤ Y.card + Y.card := by
    calc _ ≤ ∑ m : M, ((C.labCount Y m : ℝ) + Y.card / Fintype.card M) := by
          refine Finset.sum_le_sum fun m _ => (abs_sub _ _).trans_eq ?_
          rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, C.sum_labCount hY, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          gcongr
          rcases eq_or_ne (Fintype.card M : ℝ) 0 with h0 | h0
          · rw [h0]; simp
          · rw [mul_div_cancel₀ _ h0]
  unfold imb; linarith

/-- Lemma 3.6, the second part: if the sets `Y_a`, `a ∈ I`, are pairwise disjoint subsets of `Y`,
then `imb(Y ∖ ⋃_a Y_a) ≤ imb(Y) + ∑_a imb(Y_a)`. -/
lemma imb_sdiff_biUnion {ι : Type*} [DecidableEq ι] (I : Finset ι) (g : ι → Finset (Word t Q))
    (Y : Finset (Word t Q)) (hg : ∀ a ∈ I, g a ⊆ Y) (h : (I : Set ι).PairwiseDisjoint g) :
    C.imb (Y \ I.biUnion g) ≤ C.imb Y + ∑ a ∈ I, C.imb (g a) := by
  -- `s_μ(Y') = |Y' ∩ Γ_μ| - |Y'|/|ℳ|` is additive on disjoint sets
  set s : M → Finset (Word t Q) → ℝ := fun m Y' => (C.labCount Y' m : ℝ) - Y'.card / Fintype.card M
  have hs : ∀ m, s m (Y \ I.biUnion g) = s m Y - ∑ a ∈ I, s m (g a) := by
    intro m
    have h1 : ((Y \ I.biUnion g).card : ℝ) = Y.card - ∑ a ∈ I, ((g a).card : ℝ) := by
      rw [Finset.cast_card_sdiff (Finset.biUnion_subset.2 hg), Finset.card_biUnion h]
      push_cast; rfl
    have h2 : (C.labCount (Y \ I.biUnion g) m : ℝ) =
        C.labCount Y m - ∑ a ∈ I, (C.labCount (g a) m : ℝ) := by
      have e : (Y \ I.biUnion g).filter (fun c => C.dec c = some m) =
          Y.filter (fun c => C.dec c = some m) \
            I.biUnion fun a => (g a).filter fun c => C.dec c = some m := by
        ext c
        by_cases hc : C.dec c = some m <;>
          simp [hc, Finset.mem_sdiff, Finset.mem_biUnion]
      unfold labCount
      rw [e, Finset.cast_card_sdiff (Finset.biUnion_subset.2 fun a ha =>
          Finset.filter_subset_filter _ (hg a ha)),
        Finset.card_biUnion fun a ha a' ha' hne => Finset.disjoint_filter_filter (h ha ha' hne)]
      push_cast; rfl
    simp only [s]
    rw [h1, h2, Finset.sum_sub_distrib, ← Finset.sum_div]; ring
  -- the triangle inequality for every `μ`, and then the sum over `μ`
  have h3 : ∑ m, |s m (Y \ I.biUnion g)| ≤ ∑ m, |s m Y| + ∑ a ∈ I, ∑ m, |s m (g a)| := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [hs]
    exact (abs_sub _ _).trans (by gcongr; exact Finset.abs_sum_le_sum_abs _ _)
  unfold imb
  rw [← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left h3 (by norm_num)

/-- Lemma 3.6 for one subset `Z` of `Y`. -/
lemma imb_sdiff {Y Z : Finset (Word t Q)} (h : Z ⊆ Y) : C.imb (Y \ Z) ≤ C.imb Y + C.imb Z := by
  have h1 := C.imb_sdiff_biUnion {()} (fun _ => Z) Y (fun _ _ => h) (by simp)
  simpa using h1

end Decoder

/-- Hölder's inequality with `k` exponents equal to `k` (index set `J`, `|J| = k`), in the
form `Σ_ι ∏_j a_{ι j}^{1/k} ≤ ∏_j (Σ_ι a_{ι j})^{1/k}`. This is Hölder's inequality of Mathlib for
finitely many functions, applied to the counting measure on `I`. -/
lemma holder_equal_exponents {ι J : Type*} [Fintype J] (I : Finset ι) (a : ι → J → ℝ)
    (ha : ∀ x j, 0 ≤ a x j) (hJ : 0 < Fintype.card J) :
    ∑ x ∈ I, ∏ j, a x j ^ (1 / (Fintype.card J : ℝ))
      ≤ ∏ j, (∑ x ∈ I, a x j) ^ (1 / (Fintype.card J : ℝ)) := by
  have hk : (0 : ℝ) < Fintype.card J := by exact_mod_cast hJ
  have hp : (0 : ℝ) ≤ 1 / (Fintype.card J : ℝ) := by positivity
  letI : MeasurableSpace ι := ⊤
  have h := ENNReal.lintegral_prod_norm_pow_le
    (μ := MeasureTheory.Measure.count.restrict (I : Set ι)) (univ : Finset J)
    (f := fun j x => ENNReal.ofReal (a x j)) (fun j _ => measurable_from_top.aemeasurable)
    (p := fun _ => 1 / (Fintype.card J : ℝ))
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp) (fun _ _ => hp)
  simp only [MeasureTheory.lintegral_finset, MeasureTheory.Measure.count_singleton, mul_one] at h
  have hl : ∀ x, ∏ j, ENNReal.ofReal (a x j) ^ (1 / (Fintype.card J : ℝ)) =
      ENNReal.ofReal (∏ j, a x j ^ (1 / (Fintype.card J : ℝ))) := fun x => by
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ => Real.rpow_nonneg (ha x j) _]
    exact Finset.prod_congr rfl fun j _ => ENNReal.ofReal_rpow_of_nonneg (ha x j) hp
  have hr : ∀ j, (∑ x ∈ I, ENNReal.ofReal (a x j)) ^ (1 / (Fintype.card J : ℝ)) =
      ENNReal.ofReal ((∑ x ∈ I, a x j) ^ (1 / (Fintype.card J : ℝ))) := fun j => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => ha x j]
    exact ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun x _ => ha x j) hp
  simp only [hl, hr] at h
  have h0 : ∀ j, 0 ≤ (∑ x ∈ I, a x j) ^ (1 / (Fintype.card J : ℝ)) := fun j =>
    Real.rpow_nonneg (Finset.sum_nonneg fun x _ => ha x j) _
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
      Finset.prod_nonneg fun j _ => Real.rpow_nonneg (ha x j) _,
    ← ENNReal.ofReal_prod_of_nonneg fun j _ => h0 j] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun j _ => h0 j)).1 h

/-- `(∏_i x_i)^{(t-1)/t} = ∏_j (∏_{i ≠ j} x_i)^{1/t}` for `x ≥ 0`. -/
lemma prod_rpow_erase (x : Fin t → ℝ) (hx : ∀ i, 0 ≤ x i) (ht : 0 < t) :
    (∏ i, x i) ^ (((t : ℝ) - 1) / t) = ∏ j, (∏ i ∈ univ.erase j, x i) ^ (1 / (t : ℝ)) := by
  have hprod : ∀ j, 0 ≤ ∏ i ∈ univ.erase j, x i := fun j => Finset.prod_nonneg fun i _ => hx i
  rw [Real.finsetProd_rpow _ _ (fun j _ => hprod j)]
  have hcomb : ∏ j : Fin t, ∏ i ∈ univ.erase j, x i = (∏ i, x i) ^ (t - 1) := by
    have : ∀ j : Fin t, ∏ i ∈ univ.erase j, x i = ∏ i, (if i = j then 1 else x i) := by
      intro j
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.filter_ne']
    rw [Finset.prod_congr rfl fun j _ => this j, Finset.prod_comm, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.filter_ne,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hcomb, ← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i _ => hx i)]
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp

/-- Lemma 3.7 (Hölder for boxes with small projections). -/
theorem holder_small_proj {ι : Type*} (ht : 3 ≤ t) (I : Finset ι) (X : ι → Fin t → Finset Q)
    (B : Fin t → Finset Q) {Λ₀ : ℝ} (hΛ : 0 < Λ₀)
    (hproj : ∀ T : Finset (Fin t), T.card = t - 1 →
      ∑ a ∈ I, ∏ i ∈ T, ((X a i).card : ℝ) ≤ Λ₀ * ∏ i ∈ T, ((B i).card : ℝ)) :
    ∑ a ∈ I, ((box (X a)).card : ℝ) ^ (((t : ℝ) - 1) / t)
      ≤ Λ₀ * ((box B).card : ℝ) ^ (((t : ℝ) - 1) / t) := by
  have ht0 : 0 < t := by omega
  -- index the `(t-1)`-sets by the omitted coordinate
  set a : ι → Fin t → ℝ := fun x j => ∏ i ∈ univ.erase j, ((X x i).card : ℝ)
  set b : Fin t → ℝ := fun j => ∏ i ∈ univ.erase j, ((B i).card : ℝ)
  have ha : ∀ x j, 0 ≤ a x j := fun x j => Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  have hb : ∀ j, 0 ≤ b j := fun j => Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
  have hcardT : ∀ j : Fin t, (univ.erase j).card = t - 1 := fun j => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hsumj : ∀ j, ∑ x ∈ I, a x j ≤ Λ₀ * b j := fun j => hproj _ (hcardT j)
  have hbox : ∀ Y : Fin t → Finset Q, ((box Y).card : ℝ) ^ (((t : ℝ) - 1) / t) =
      ∏ j, (∏ i ∈ univ.erase j, ((Y i).card : ℝ)) ^ (1 / (t : ℝ)) := by
    intro Y
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact prod_rpow_erase _ (fun i => Nat.cast_nonneg _) ht0
  have hcard : (Fintype.card (Fin t) : ℝ) = t := by simp
  calc ∑ x ∈ I, ((box (X x)).card : ℝ) ^ (((t : ℝ) - 1) / t)
      = ∑ x ∈ I, ∏ j, a x j ^ (1 / (Fintype.card (Fin t) : ℝ)) := by
        rw [hcard]
        exact Finset.sum_congr rfl fun x _ => hbox (X x)
    _ ≤ ∏ j, (∑ x ∈ I, a x j) ^ (1 / (Fintype.card (Fin t) : ℝ)) :=
        holder_equal_exponents I a ha (by simp; omega)
    _ ≤ ∏ j, (Λ₀ * b j) ^ (1 / (t : ℝ)) := by
        rw [hcard]
        gcongr with j _
        all_goals first
          | exact hsumj j
          | exact Finset.sum_nonneg fun x _ => ha x j
          | positivity
    _ = Λ₀ * ((box B).card : ℝ) ^ (((t : ℝ) - 1) / t) := by
        rw [hbox B]
        simp only [Real.mul_rpow hΛ.le (hb _), Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ.le]
        have : (1 / (t : ℝ)) * t = 1 := by field_simp
        rw [this, Real.rpow_one]

end Cnmc
