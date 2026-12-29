/-
# "Proceed as if `V` were uniform", worst-case form

`exists_cap_wme`: if `V = g(B, Z)` is `D`-close to uniform given `Z`, there are smaller weights
`P·w(B, Z)` that lose mass at most `3D` and on which `V` has worst-case min-entropy
`log |κ| - 2` given `Z`. The cap is the one of `exists_cap` (`exists_cap_pt`, same proof, with the
pointwise bound as conclusion); then the fibres of `Z` that lost more than half of their mass are
removed (they have total mass at most `2D`).
-/
import Pseudorandom.Li51.Wme

open Finset

namespace Prob

variable {Ω α β ζ κ : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype ζ] [DecidableEq ζ] [Fintype κ] [DecidableEq κ]

lemma exists_cap_pt [Nonempty κ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {Z : Ω → ζ}
    {B : Ω → β} {V : Ω → κ} (gV : β → ζ → κ)
    (hV : ∀ ω, V ω = gV (B ω) (Z ω)) {D : ℝ} (hδ : dev P V Z ≤ D) :
    ∃ w : β → ζ → ℝ, (∀ b z, 0 ≤ w b z ∧ w b z ≤ 1) ∧
      mass P - mass (fun ω => P ω * w (B ω) (Z ω)) ≤ D ∧
      ∀ q z, law (fun ω => P ω * w (B ω) (Z ω)) (fun ω => (V ω, Z ω)) (q, z) ≤
        2 * law P Z z / Fintype.card κ := by
  classical
  have hκ : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  set L : κ → ζ → ℝ := fun q z => law P (fun ω => (V ω, Z ω)) (q, z) with hL
  set c : ζ → ℝ := fun z => 2 * law P Z z / Fintype.card κ with hc
  set w0 : κ → ζ → ℝ := fun q z => if L q z ≤ c z then 1 else c z / L q z with hw0
  set w : β → ζ → ℝ := fun b z => w0 (gV b z) z with hw
  have hc0 : ∀ z, 0 ≤ c z := fun z =>
    div_nonneg (mul_nonneg zero_le_two (law_nonneg hP Z z)) hκ.le
  have hL0 : ∀ q z, 0 ≤ L q z := fun q z => law_nonneg hP _ _
  have hw01 : ∀ q z, 0 ≤ w0 q z ∧ w0 q z ≤ 1 := by
    intro q z; simp only [hw0]
    split_ifs with h
    · exact ⟨zero_le_one, le_rfl⟩
    · push_neg at h
      have hLpos : 0 < L q z := lt_of_le_of_lt (hc0 z) h
      exact ⟨div_nonneg (hc0 z) hLpos.le, (div_le_one hLpos).2 h.le⟩
  set P' : Ω → ℝ := fun ω => P ω * w (B ω) (Z ω) with hP'
  -- the law of `(V, Z)` under the new weights is `min (L, c)`
  have hlaw : ∀ q z, law P' (fun ω => (V ω, Z ω)) (q, z) = L q z * w0 q z := by
    intro q z
    simp only [hL, law, sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : (V ω, Z ω) = (q, z)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only at h1 h2
      rw [if_pos h, if_pos h]
      have hg : gV (B ω) z = q := by rw [← h2, ← hV ω, h1]
      show P ω * w0 (gV (B ω) (Z ω)) (Z ω) = P ω * w0 q z
      rw [h2, hg]
    · rw [if_neg h, if_neg h, zero_mul]
  have hmin : ∀ q z, L q z * w0 q z = min (L q z) (c z) := by
    intro q z; simp only [hw0]
    split_ifs with h
    · rw [mul_one, min_eq_left h]
    · push_neg at h
      have hLpos : 0 < L q z := lt_of_le_of_lt (hc0 z) h
      rw [min_eq_right h.le]; field_simp
  have hlost : mass P - mass P' ≤ D := by
    have hm' : mass P' = ∑ z, ∑ q, min (L q z) (c z) := by
      unfold mass; rw [← sum_law P' (fun ω => (V ω, Z ω)), Fintype.sum_prod_type, sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun q _ => by rw [hlaw, hmin]
    have hm : mass P = ∑ z, ∑ q, L q z := by
      unfold mass; rw [← sum_law P (fun ω => (V ω, Z ω)), Fintype.sum_prod_type, sum_comm]
    have hz : ∀ z, ∑ q, L q z - ∑ q, min (L q z) (c z) ≤
        (1 / 2) * ∑ q, |L q z - law P Z z / Fintype.card κ| := by
      intro z
      rw [← sum_sub_distrib, ← sum_pos_part]
      · refine sum_le_sum fun q _ => ?_
        have : law P Z z / Fintype.card κ ≤ c z := by
          simp only [hc]; rw [mul_div_assoc]
          have := div_nonneg (law_nonneg hP Z z) hκ.le; linarith
        rcases le_total (L q z) (c z) with h | h
        · rw [min_eq_left h, sub_self]; exact le_max_right _ _
        · rw [min_eq_right h]; exact (by linarith : L q z - c z ≤ L q z - law P Z z / Fintype.card κ).trans (le_max_left _ _)
      · rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        have : ∑ q, L q z = law P Z z := law_snd P V Z z
        rw [this]; field_simp; ring
    have hdev : dev P V Z = ∑ z, (1 / 2) * ∑ q, |L q z - law P Z z / Fintype.card κ| := by
      unfold dev; rw [sum_comm, mul_sum]
    have hdiff : mass P - mass P' = ∑ z, (∑ q, L q z - ∑ q, min (L q z) (c z)) := by
      rw [hm', hm, ← sum_sub_distrib]
    rw [hdiff]
    calc _ ≤ ∑ z, (1 / 2) * ∑ q, |L q z - law P Z z / Fintype.card κ| := sum_le_sum fun z _ => hz z
      _ = dev P V Z := hdev.symm
      _ ≤ _ := hδ
  refine ⟨w, fun b z => hw01 _ _, hlost, fun q z => ?_⟩
  rw [hlaw, hmin]; exact min_le_right _ _

lemma exists_cap_wme [Nonempty κ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {Z : Ω → ζ}
    {B : Ω → β} {V : Ω → κ} (gV : β → ζ → κ)
    (hV : ∀ ω, V ω = gV (B ω) (Z ω)) {D : ℝ} (hδ : dev P V Z ≤ D) :
    ∃ w : β → ζ → ℝ, (∀ b z, 0 ≤ w b z ∧ w b z ≤ 1) ∧
      mass P - mass (fun ω => P ω * w (B ω) (Z ω)) ≤ 3 * D ∧
      WME (fun ω => P ω * w (B ω) (Z ω)) V Z (Real.logb 2 (Fintype.card κ) - 2) := by
  classical
  have hκ : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  obtain ⟨w1, hw1, hlost1, hpt⟩ := exists_cap_pt hP gV hV hδ
  set P1 : Ω → ℝ := fun ω => P ω * w1 (B ω) (Z ω) with hP1
  have hP1le : ∀ ω, P1 ω ≤ P ω := fun ω => by
    simp only [hP1]; exact mul_le_of_le_one_right (hP ω) (hw1 _ _).2
  have hP10 : ∀ ω, 0 ≤ P1 ω := fun ω => mul_nonneg (hP ω) (hw1 _ _).1
  -- keep the fibres that kept at least half of their mass
  set G : ζ → ℝ := fun z => if law P Z z ≤ 2 * law P1 Z z then 1 else 0 with hG
  have hG01 : ∀ z, 0 ≤ G z ∧ G z ≤ 1 := fun z => by simp only [hG]; split_ifs <;> norm_num
  refine ⟨fun b z => w1 b z * G z, fun b z => ⟨mul_nonneg (hw1 b z).1 (hG01 z).1,
    mul_le_one₀ (hw1 b z).2 (hG01 z).1 (hG01 z).2⟩, ?_, ?_⟩
  · have hlawZ : ∀ z, law P1 Z z ≤ law P Z z := fun z => by
      unfold law; exact sum_le_sum fun ω _ => by split_ifs <;> simp [hP1le ω]
    have e1 : mass (fun ω => P ω * (w1 (B ω) (Z ω) * G (Z ω))) = ∑ z, G z * law P1 Z z := by
      rw [sum_law_mul P1 Z G]; unfold mass; exact sum_congr rfl fun ω _ => by simp only [hP1]; ring
    have e2 : mass P1 = ∑ z, law P1 Z z := (sum_law P1 Z).symm
    have e3 : mass P = ∑ z, law P Z z := (sum_law P Z).symm
    have hz : ∀ z, law P1 Z z - G z * law P1 Z z ≤ 2 * (law P Z z - law P1 Z z) := by
      intro z; simp only [hG]; split_ifs with h
      · have := hlawZ z; linarith
      · push_neg at h; have := law_nonneg hP10 Z z; linarith
    have : mass P1 - mass (fun ω => P ω * (w1 (B ω) (Z ω) * G (Z ω))) ≤
        2 * (mass P - mass P1) := by
      rw [e1, e2, e3, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
      exact sum_le_sum fun z _ => hz z
    linarith
  · intro q z
    have e : ∀ (Y : Ω → κ × ζ) (y : κ × ζ) (hY : ∀ ω, (Y ω).2 = Z ω),
        law (fun ω => P ω * (w1 (B ω) (Z ω) * G (Z ω))) Y y = G y.2 * law P1 Y y := by
      intro Y y hY; unfold law; rw [mul_sum]; refine sum_congr rfl fun ω _ => ?_
      by_cases h : Y ω = y
      · rw [if_pos h, if_pos h]
        have hz : Z ω = y.2 := by rw [← hY ω, h]
        simp only [hP1]; rw [hz]; ring
      · simp [h]
    have eZ : law (fun ω => P ω * (w1 (B ω) (Z ω) * G (Z ω))) Z z = G z * law P1 Z z := by
      unfold law; rw [mul_sum]; refine sum_congr rfl fun ω _ => ?_
      by_cases h : Z ω = z
      · rw [if_pos h, if_pos h]; simp only [hP1]; rw [h]; ring
      · simp [h]
    rw [e (fun ω => (V ω, Z ω)) (q, z) (fun _ => rfl), eZ]
    have h4 : (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card κ) - 2)) = 4 / Fintype.card κ := by
      rw [neg_sub, Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hκ]
      norm_num
    rw [h4]
    simp only [hG]; split_ifs with h
    · rw [one_mul, one_mul]
      calc law P1 (fun ω => (V ω, Z ω)) (q, z) ≤ 2 * law P Z z / Fintype.card κ := hpt q z
        _ ≤ 2 * (2 * law P1 Z z) / Fintype.card κ := by gcongr
        _ = _ := by ring
    · simp

end Prob
