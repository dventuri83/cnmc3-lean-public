/-
# Statistical distance (Appendix A.1 of the paper)
-/
import CnmcLean.Section2

open Finset Classical

namespace Paper

noncomputable section

/-! ### Statistical distance and events -/

section SDLemmas

variable {α β : Type}

lemma summable_toReal (P : PMF α) : Summable fun a => (P a).toReal :=
  ENNReal.summable_toReal P.tsum_coe_ne_top

lemma tsum_toReal (P : PMF α) : ∑' a, (P a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun a => P.apply_ne_top a, P.tsum_coe, ENNReal.toReal_one]

lemma event_toReal (P : PMF α) (E : Set α) :
    (P.toOuterMeasure E).toReal = ∑' a, E.indicator (fun a => (P a).toReal) a := by
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun a => ?_
    by_cases h : a ∈ E <;> simp [h]
  · intro a
    by_cases h : a ∈ E <;> simp [h, P.apply_ne_top a]

lemma event_ne_top (P : PMF α) (E : Set α) : P.toOuterMeasure E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [PMF.toOuterMeasure_apply, ← P.tsum_coe]
    exact tsum_le_tsum fun a => Set.indicator_le_self _ _ _)

lemma summable_abs_sub (P P' : PMF α) : Summable fun a => |(P a).toReal - (P' a).toReal| :=
  ((summable_toReal P).sub (summable_toReal P')).abs

lemma SD_nonneg (P P' : PMF α) : 0 ≤ SD P P' :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)

lemma SD_comm (P P' : PMF α) : SD P P' = SD P' P := by
  unfold SD; simp only [abs_sub_comm]

lemma SD_self (P : PMF α) : SD P P = 0 := by simp [SD]

lemma SD_triangle (P P' P'' : PMF α) : SD P P'' ≤ SD P P' + SD P' P'' := by
  unfold SD
  rw [← mul_add, ← (summable_abs_sub P P').tsum_add (summable_abs_sub P' P'')]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (summable_abs_sub P P'').tsum_le_tsum (fun a => abs_sub_le _ _ _)
    ((summable_abs_sub P P').add (summable_abs_sub P' P''))

/-- `Pr[X ∈ E] ≤ Pr[Y ∈ E] + SD(X; Y)`. -/
lemma event_le_add_SD (P P' : PMF α) (E : Set α) :
    (P.toOuterMeasure E).toReal ≤ (P'.toOuterMeasure E).toReal + SD P P' := by
  rw [event_toReal, event_toReal]
  have s1 := (summable_toReal P).indicator E
  have s2 := (summable_toReal P').indicator E
  have s3 := (summable_toReal P).sub (summable_toReal P')
  have key : ∑' a, (E.indicator (fun a => (P a).toReal) a -
      E.indicator (fun a => (P' a).toReal) a) ≤
      ∑' a, (1 / 2) * (|(P a).toReal - (P' a).toReal| + ((P a).toReal - (P' a).toReal)) := by
    refine (s1.sub s2).tsum_le_tsum (fun a => ?_) (((summable_abs_sub P P').add s3).mul_left _)
    by_cases h : a ∈ E
    · simp only [h, Set.indicator_of_mem]
      linarith [le_abs_self ((P a).toReal - (P' a).toReal)]
    · simp only [h, not_false_eq_true, Set.indicator_of_notMem, sub_self]
      linarith [neg_abs_le ((P a).toReal - (P' a).toReal)]
  rw [s1.tsum_sub s2, tsum_mul_left, (summable_abs_sub P P').tsum_add s3,
    (summable_toReal P).tsum_sub (summable_toReal P'), tsum_toReal, tsum_toReal] at key
  unfold SD
  linarith

/-- If `Pr[X ∈ E] ≤ Pr[Y ∈ E] + ε` for every event `E`, then `SD(X; Y) ≤ ε`. -/
lemma SD_le_of_events {P P' : PMF α} {ε : ℝ}
    (h : ∀ E : Set α, (P.toOuterMeasure E).toReal ≤ (P'.toOuterMeasure E).toReal + ε) :
    SD P P' ≤ ε := by
  set E : Set α := {a | (P' a).toReal ≤ (P a).toReal}
  have hE := h E
  rw [event_toReal, event_toReal] at hE
  have s1 := (summable_toReal P).indicator E
  have s2 := (summable_toReal P').indicator E
  have s3 := (summable_toReal P).sub (summable_toReal P')
  have key : ∑' a, |(P a).toReal - (P' a).toReal| =
      ∑' a, (2 * (E.indicator (fun a => (P a).toReal) a - E.indicator (fun a => (P' a).toReal) a) -
        ((P a).toReal - (P' a).toReal)) := by
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ E
    · have ha' : (P' a).toReal ≤ (P a).toReal := ha
      simp only [ha, Set.indicator_of_mem]
      rw [abs_of_nonneg (by linarith)]; ring
    · have ha' : (P a).toReal < (P' a).toReal := not_le.1 ha
      simp only [ha, not_false_eq_true, Set.indicator_of_notMem]
      rw [abs_of_neg (by linarith)]; ring
  unfold SD
  rw [key, ((s1.sub s2).mul_left 2).tsum_sub s3, tsum_mul_left, s1.tsum_sub s2,
    (summable_toReal P).tsum_sub (summable_toReal P'), tsum_toReal, tsum_toReal]
  linarith

lemma event_le_one (P : PMF α) (E : Set α) : (P.toOuterMeasure E).toReal ≤ 1 := by
  rw [event_toReal, ← tsum_toReal P]
  refine ((summable_toReal P).indicator E).tsum_le_tsum (fun a => ?_) (summable_toReal P)
  exact Set.indicator_le_self' (fun _ _ => ENNReal.toReal_nonneg) a

lemma SD_le_one (P P' : PMF α) : SD P P' ≤ 1 :=
  SD_le_of_events fun E => by
    have := event_le_one P E
    have : 0 ≤ (P'.toOuterMeasure E).toReal := ENNReal.toReal_nonneg
    linarith

/-- Lemma A.1(a): a function does not increase the statistical distance. -/
lemma SD_map_le (P P' : PMF α) (F : α → β) : SD (P.map F) (P'.map F) ≤ SD P P' :=
  SD_le_of_events fun E => by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    exact event_le_add_SD P P' _

/-- Lemma A.1(d): the distance of two mixtures with the same weights is at most the largest of
the distances. -/
lemma SD_bind_le (A : PMF α) (F F' : α → PMF β) {ε : ℝ}
    (h : ∀ a, a ∈ A.support → SD (F a) (F' a) ≤ ε) : SD (A.bind F) (A.bind F') ≤ ε := by
  obtain ⟨a₀, ha₀⟩ := A.support_nonempty
  have hε : 0 ≤ ε := (SD_nonneg _ _).trans (h a₀ ha₀)
  refine SD_le_of_events fun E => ?_
  have key : (A.bind F).toOuterMeasure E ≤ (A.bind F').toOuterMeasure E + ENNReal.ofReal ε := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    calc ∑' a, A a * (F a).toOuterMeasure E
        ≤ ∑' a, (A a * (F' a).toOuterMeasure E + A a * ENNReal.ofReal ε) := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : a ∈ A.support
          · rw [← mul_add]
            gcongr
            rw [← ENNReal.ofReal_toReal (event_ne_top (F a) E),
              ← ENNReal.ofReal_toReal (event_ne_top (F' a) E),
              ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε]
            exact ENNReal.ofReal_le_ofReal
              ((event_le_add_SD _ _ E).trans (by linarith [h a ha]))
          · rw [(A.apply_eq_zero_iff a).2 ha]; simp
      _ = _ := by rw [tsum_add, ENNReal.tsum_mul_right, A.tsum_coe, one_mul]
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨event_ne_top _ _, ENNReal.ofReal_ne_top⟩) key
  rwa [ENNReal.toReal_add (event_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    at this

/-! ### Uniform distributions on finite sets -/

lemma unif_apply (Y : Finset α) (h : Y.Nonempty) (a : α) :
    unif Y h a = if a ∈ Y then (Y.card : ENNReal)⁻¹ else 0 := rfl

lemma unif_toReal (Y : Finset α) (h : Y.Nonempty) (a : α) :
    (unif Y h a).toReal = if a ∈ Y then (Y.card : ℝ)⁻¹ else 0 := by
  rw [unif_apply]
  split_ifs <;> simp

/-- `Pr[κ(C) = b] = (1/|Y|) ∑_{c ∈ Y} Pr[κ(c) = b]` for `C` uniform on `Y`. -/
lemma unif_bind_toReal (Y : Finset α) (h : Y.Nonempty) (κ : α → PMF β) (b : β) :
    (((unif Y h).bind κ) b).toReal = (Y.card : ℝ)⁻¹ * ∑ c ∈ Y, (κ c b).toReal := by
  rw [PMF.bind_apply, tsum_eq_sum (s := Y), ENNReal.toReal_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [ENNReal.toReal_mul, unif_toReal, ite_eq_left hc]
  · intro c _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  · intro c hc
    rw [unif_apply, ite_eq_right hc, zero_mul]

/-- Lemma A.1(c), for a uniform `C` and the level sets of a function `G`: the distance is at most
the average of the distances, conditioned on the value of `G(C)`. -/
lemma SD_unif_split {δ : Type} (Y : Finset α) (h : Y.Nonempty) (G : α → δ)
    (κ κ' : α → PMF β) (d : δ → ℝ)
    (hd : ∀ (a : δ) (ha : (Y.filter (fun c => G c = a)).Nonempty),
      SD ((unif _ ha).bind κ) ((unif _ ha).bind κ') ≤ d a) :
    SD ((unif Y h).bind κ) ((unif Y h).bind κ') ≤
      ∑ a ∈ Y.image G, ((Y.filter (fun c => G c = a)).card : ℝ) / Y.card * d a := by
  have hY : (0 : ℝ) < Y.card := by exact_mod_cast h.card_pos
  set Ya : δ → Finset α := fun a => Y.filter (fun c => G c = a)
  -- pointwise decomposition
  have key : ∀ (κ : α → PMF β) (b : β), (((unif Y h).bind κ) b).toReal =
      ∑ a ∈ (Y.image G).attach, ((Ya a).card : ℝ) / Y.card *
        (((unif (Ya a) (by
          obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 a.2
          exact ⟨c, Finset.mem_filter.2 ⟨hc, hca⟩⟩)).bind κ) b).toReal := by
    intro κ b
    rw [unif_bind_toReal, ← Finset.sum_fiberwise_of_maps_to (s := Y) (t := Y.image G) (g := G)
      (fun c hc => Finset.mem_image_of_mem G hc), Finset.mul_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hne : (Ya a).Nonempty := by
      obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 a.2
      exact ⟨c, Finset.mem_filter.2 ⟨hc, hca⟩⟩
    have : (0 : ℝ) < (Ya a).card := by exact_mod_cast hne.card_pos
    rw [unif_bind_toReal]
    field_simp
    rfl
  rw [← Finset.sum_attach]
  have hs : ∀ a ∈ (Y.image G).attach, Summable fun b => ((Ya a).card : ℝ) / Y.card *
      |(((unif (Ya a) (by
          obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 a.2
          exact ⟨c, Finset.mem_filter.2 ⟨hc, hca⟩⟩)).bind κ) b).toReal -
        (((unif (Ya a) (by
          obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 a.2
          exact ⟨c, Finset.mem_filter.2 ⟨hc, hca⟩⟩)).bind κ') b).toReal| :=
    fun a _ => (summable_abs_sub _ _).mul_left _
  calc SD ((unif Y h).bind κ) ((unif Y h).bind κ')
      ≤ (1 / 2) * ∑' b, ∑ a ∈ (Y.image G).attach, ((Ya a).card : ℝ) / Y.card *
          |(((unif (Ya a) (by
            obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 a.2
            exact ⟨c, Finset.mem_filter.2 ⟨hc, hca⟩⟩)).bind κ) b).toReal -
          (((unif (Ya a) (by
            obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 a.2
            exact ⟨c, Finset.mem_filter.2 ⟨hc, hca⟩⟩)).bind κ') b).toReal| := by
        unfold SD
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (summable_abs_sub _ _).tsum_le_tsum (fun b => ?_) (summable_sum hs)
        rw [key κ b, key κ' b, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    _ = ∑ a ∈ (Y.image G).attach, ((Ya a).card : ℝ) / Y.card *
          SD ((unif (Ya a) (by
            obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 a.2
            exact ⟨c, Finset.mem_filter.2 ⟨hc, hca⟩⟩)).bind κ) ((unif (Ya a) (by
            obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 a.2
            exact ⟨c, Finset.mem_filter.2 ⟨hc, hca⟩⟩)).bind κ') := by
        rw [Summable.tsum_finsetSum hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [tsum_mul_left]
        unfold SD; ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (hd _ _) (by positivity)

/-- The same randomised map, applied to two random variables, does not increase their distance. -/
lemma SD_bind_left_le [Fintype α] (P P' : PMF α) (κ : α → PMF β) :
    SD (P.bind κ) (P'.bind κ) ≤ SD P P' := by
  have key : ∀ (P : PMF α) (b : β), ((P.bind κ) b).toReal = ∑ a, (P a).toReal * (κ a b).toReal := by
    intro P b
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · intro a _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have hs : ∀ a ∈ (univ : Finset α), Summable fun b =>
      |(P a).toReal - (P' a).toReal| * (κ a b).toReal :=
    fun a _ => (summable_toReal (κ a)).mul_left _
  unfold SD
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑' b, |((P.bind κ) b).toReal - ((P'.bind κ) b).toReal|
      ≤ ∑' b, ∑ a, |(P a).toReal - (P' a).toReal| * (κ a b).toReal := by
        refine (summable_abs_sub _ _).tsum_le_tsum (fun b => ?_) (summable_sum hs)
        rw [key P b, key P' b, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [← sub_mul, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg (a := κ a b))]
    _ = ∑' a, |(P a).toReal - (P' a).toReal| := by
        rw [Summable.tsum_finsetSum hs, tsum_fintype]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [tsum_mul_left, tsum_toReal, mul_one]

/-- The uniform distributions on `Y' ⊆ Y` have distance at most `|Y ∖ Y'|/|Y|`. -/
lemma SD_unif_subset [Fintype α] {Y Y' : Finset α} (h : Y.Nonempty) (h' : Y'.Nonempty)
    (hs : Y' ⊆ Y) : SD (unif Y' h') (unif Y h) ≤ ((Y \ Y').card : ℝ) / Y.card := by
  have hY : (0 : ℝ) < Y.card := by exact_mod_cast h.card_pos
  have hY' : (0 : ℝ) < Y'.card := by exact_mod_cast h'.card_pos
  have hle : (Y'.card : ℝ) ≤ Y.card := by exact_mod_cast Finset.card_le_card hs
  have hc : ((Y \ Y').card : ℝ) = Y.card - Y'.card := by
    rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs)]
  have hinv : (Y.card : ℝ)⁻¹ ≤ (Y'.card : ℝ)⁻¹ := inv_anti₀ hY' hle
  unfold SD
  rw [tsum_fintype]
  have e : ∀ a, |(unif Y' h' a).toReal - (unif Y h a).toReal| =
      (if a ∈ Y' then (Y'.card : ℝ)⁻¹ - (Y.card : ℝ)⁻¹ else 0) +
        (if a ∈ Y \ Y' then (Y.card : ℝ)⁻¹ else 0) := by
    intro a
    rw [unif_toReal Y' h', unif_toReal Y h]
    by_cases h1 : a ∈ Y'
    · simp [h1, hs h1, abs_of_nonneg (sub_nonneg.2 hinv)]
    · by_cases h2 : a ∈ Y <;> simp [h1, h2]
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hc]
  field_simp
  linarith

/-- Lemma A.1(c), for pairs with a common first component in a finite set. -/
lemma SD_pair [Fintype α] (R R' : PMF (α × β)) :
    SD R R' = ∑ a, (1 / 2) * ∑' b, |(R (a, b)).toReal - (R' (a, b)).toReal| := by
  unfold SD
  rw [(summable_abs_sub R R').tsum_prod, tsum_fintype, Finset.mul_sum]

end SDLemmas

end

end Paper
