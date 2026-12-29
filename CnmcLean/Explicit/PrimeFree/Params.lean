/-
# Parameters of the prime-free extractor (Definition C.29)
-/
import CnmcLean.Explicit.PrimeFree.Cited17

open Finset Filter

namespace Cnmc

namespace Explicit

/-! ### `L = ⌈log₂ n⌉` -/

/-- `L = ⌈log₂ n⌉`. -/
def flL (n : ℕ) : ℕ := Nat.clog 2 n

lemma flL_le (n : ℕ) (hn : 1 < n) : (flL n : ℝ) ≤ Real.logb 2 n + 1 := by
  have h := Nat.pow_pred_clog_lt_self 2 hn
  have h1 : ((2 : ℝ) ^ ((flL n).pred : ℝ)) < n := by
    rw [Real.rpow_natCast]; exact_mod_cast h
  have h2 : (((flL n).pred : ℕ) : ℝ) < Real.logb 2 n := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]; exact h1
  have h3 : flL n ≤ (flL n).pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
  have h4 : (flL n : ℝ) ≤ ((flL n).pred : ℕ) + 1 := by exact_mod_cast h3
  linarith

lemma logb_le_flL (n : ℕ) (hn : 0 < n) : Real.logb 2 n ≤ flL n := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) n
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hn), Real.rpow_natCast]
  exact_mod_cast h

lemma one_le_flL (n : ℕ) (hn : 1 < n) : 1 ≤ flL n := by
  unfold flL
  have := Nat.le_pow_clog (by norm_num : 1 < 2) n
  rcases Nat.eq_zero_or_pos (Nat.clog 2 n) with h | h
  · rw [h] at this; omega
  · exact h

/-- `A L² ≤ n` for all large `n`. -/
lemma ev_flL_sq (A : ℝ) : ∀ᶠ n : ℕ in atTop, A * (flL n : ℝ) ^ 2 ≤ n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log 2 ^ 2 / (4 * (|A| + 1)) := by positivity
  have hO := (Real.isLittleO_pow_log_id_atTop (n := 2)).def hc
  have hO' := tendsto_natCast_atTop_atTop.eventually hO
  filter_upwards [hO', eventually_ge_atTop 2] with n h1 h2
  have hn1 : (1 : ℝ) < n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) < n := by linarith
  simp only [id, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (by positivity), abs_of_pos hn0] at h1
  have hL := flL_le n h2
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast h2)
  have hb : Real.logb 2 n = Real.log n / Real.log 2 := rfl
  have hb1 : (1 : ℝ) ≤ Real.logb 2 n := by rw [hb, le_div_iff₀ hl2]; linarith
  have hL2 : (flL n : ℝ) ≤ 2 * (Real.log n / Real.log 2) := by rw [← hb]; linarith
  have hL0 : (0 : ℝ) ≤ flL n := Nat.cast_nonneg _
  have hsq : (flL n : ℝ) ^ 2 ≤ 4 * Real.log n ^ 2 / Real.log 2 ^ 2 := by
    calc (flL n : ℝ) ^ 2 ≤ (2 * (Real.log n / Real.log 2)) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have h3 : 4 * Real.log n ^ 2 / Real.log 2 ^ 2 ≤ n / (|A| + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * (|A| + 1))
    have e : 4 * (|A| + 1) * (Real.log 2 ^ 2 / (4 * (|A| + 1)) * n) = Real.log 2 ^ 2 * n := by
      field_simp
    nlinarith
  have h4 : (flL n : ℝ) ^ 2 * (|A| + 1) ≤ n := by
    have := hsq.trans h3
    rwa [le_div_iff₀ (by positivity)] at this
  have h5 : A * (flL n : ℝ) ^ 2 ≤ |A| * (flL n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
  nlinarith [sq_nonneg (flL n : ℝ)]

/-- `L ≥ M` for all large `n`. -/
lemma ev_flL_ge (M : ℕ) : ∀ᶠ n : ℕ in atTop, M ≤ flL n := by
  filter_upwards [eventually_ge_atTop (2 ^ M)] with n hn
  have := Nat.clog_mono_right 2 hn
  rwa [Nat.clog_pow 2 M (by norm_num)] at this


/-! ### The lengths of Definition C.29 -/

/-- `σ = ρ/(4 c♭_cb)`, written `min(ρ/4, ρ/(4C))` so that `σ ≤ ρ/4` for every `C` (the two agree for
`C ≥ 1`). -/
noncomputable def flσ (C : ℝ) : ℝ := min (shρ / 4) (shρ / (4 * C))
/-- `E = ⌊σn/L⌋`. -/
noncomputable def flE (C : ℝ) (n : ℕ) : ℕ := ⌊flσ C * n / flL n⌋₊
/-- `n₁ = E`, `r = ⌊E/4⌋`, the deficiency `D = ⌊E/3⌋`, `n₅` the rest (as in `shN5`, without the
free coefficient), the number of higher coefficients, and the advice length `a = 2n₁ + 2r`. -/
noncomputable def flN1 (C : ℝ) (n : ℕ) : ℕ := flE C n
noncomputable def flR (C : ℝ) (n : ℕ) : ℕ := flE C n / 4
noncomputable def flD (C : ℝ) (n : ℕ) : ℕ := flE C n / 3
noncomputable def flN5 (C : ℝ) (n : ℕ) : ℕ := n - (flN1 C n + shN3 n + shN4 n + flR C n)
noncomputable def flDm (C : ℝ) (n : ℕ) : ℕ := (shN3 n + shN4 n + flN5 C n) / flR C n + 1
noncomputable def flA (C : ℝ) (n : ℕ) : ℕ := 2 * flN1 C n + 2 * flR C n
/-- `ε_cb = 2^{-E}`. -/
noncomputable def flEcb (C : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (-(flE C n : ℝ))

lemma flσ_le (C : ℝ) : flσ C ≤ shρ / 4 := min_le_left _ _

lemma flσ_eq {C : ℝ} (hC : 1 ≤ C) : flσ C = shρ / (4 * C) := by
  unfold flσ; apply min_eq_right
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) < shρ := by unfold shρ; norm_num
  nlinarith

lemma flσ_pos {C : ℝ} (hC : 0 < C) : 0 < flσ C :=
  lt_min (by unfold shρ; norm_num) (div_pos (by unfold shρ; norm_num) (by positivity))

lemma flE_le_n (C : ℝ) (n : ℕ) : flE C n ≤ n := by
  apply Nat.floor_le_of_le
  have hσ : flσ C ≤ 1 := (flσ_le C).trans (by unfold shρ; norm_num)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases Nat.eq_zero_or_pos (flL n) with h | h
  · rw [h]; simp
  · have hL : (1 : ℝ) ≤ flL n := by exact_mod_cast h
    rcases le_or_gt 0 (flσ C * n) with h2 | h2
    · calc flσ C * n / flL n ≤ flσ C * n := div_le_self h2 hL
        _ ≤ 1 * n := mul_le_mul_of_nonneg_right hσ hn
        _ = n := one_mul _
    · exact (div_neg_of_neg_of_pos h2 (by linarith)).le.trans hn

lemma flE_upper {C : ℝ} (hC : 0 < C) (n : ℕ) (hn : 1 < n) :
    (flE C n : ℝ) * flL n ≤ flσ C * n := by
  have hL : (0 : ℝ) < flL n := by exact_mod_cast one_le_flL n hn
  have : (flE C n : ℝ) ≤ flσ C * n / flL n :=
    Nat.floor_le (div_nonneg (mul_nonneg (flσ_pos hC).le (Nat.cast_nonneg n)) hL.le)
  rwa [le_div_iff₀ hL] at this

lemma flE_lower (C : ℝ) (n : ℕ) : flσ C * n / flL n - 1 ≤ flE C n := by
  have := Nat.lt_floor_add_one (flσ C * n / flL n); unfold flE; linarith

/-- `E ≥ M` for all large `n`. -/
lemma ev_flE_ge {C : ℝ} (hC : 0 < C) (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ flE C n := by
  have hσ := flσ_pos hC
  filter_upwards [ev_flL_sq ((|M| + 1) / flσ C), eventually_ge_atTop 2] with n h1 h2
  have hL1 : (1 : ℝ) ≤ flL n := by exact_mod_cast one_le_flL n h2
  have h3 : (|M| + 1) / flσ C * flL n ≤ n := by
    refine le_trans ?_ h1
    have : (flL n : ℝ) ≤ (flL n : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h4 : |M| + 1 ≤ flσ C * n / flL n := by
    rw [le_div_iff₀ (by linarith)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ] at h3; linarith
  have := flE_lower C n
  have := le_abs_self M
  linarith

/-- `E ≤ δn` for all large `n`. -/
lemma ev_flE_le {C : ℝ} (hC : 0 < C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (flE C n : ℝ) ≤ δ * n := by
  have hσ := flσ_pos hC
  filter_upwards [ev_flL_ge ⌈flσ C / δ⌉₊, eventually_ge_atTop 2] with n h1 h2
  have hL : flσ C / δ ≤ flL n := (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hL0 : (0 : ℝ) < flL n := by exact_mod_cast one_le_flL n h2
  have h3 := flE_upper hC n h2
  have h4 : flσ C ≤ δ * flL n := by rwa [div_le_iff₀ hδ, mul_comm] at hL
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h5 : (flE C n : ℝ) * flL n ≤ δ * n * flL n := by nlinarith
  exact le_of_mul_le_mul_right h5 hL0

end Explicit

end Cnmc
