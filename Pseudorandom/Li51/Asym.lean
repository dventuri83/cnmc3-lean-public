/-
# Three asymptotic facts used to choose the parameters of Lemma 5.1

All are about `d → ∞` along the naturals: a linear function beats a constant (`ev_const_le`),
it beats `log₂ d` (`ev_logb_le`), and an exponential `2^{-(cd - c₀)}` times a linear function is
eventually below `2^{-γd}` for every `γ < c` (`ev_poly_exp`).
-/
import Mathlib

open Filter

namespace Prob

lemma ev_const_le {c : ℝ} (hc : 0 < c) (c0 : ℝ) : ∀ᶠ d : ℕ in atTop, c0 ≤ c * d := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (c0 / c)] with d hd
  rw [div_le_iff₀ hc] at hd; linarith

lemma ev_logb_le {c : ℝ} (hc : 0 < c) : ∀ᶠ d : ℕ in atTop, Real.logb 2 d ≤ c * d := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := Real.isLittleO_log_id_atTop.def (show 0 < c * Real.log 2 by positivity)
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [h2] with d hd
  simp only [Real.norm_eq_abs, id, Nat.abs_cast] at hd
  rw [Real.logb, div_le_iff₀ hl]
  have := le_abs_self (Real.log d)
  nlinarith

lemma ev_poly_exp {A B c γ : ℝ} (c0 : ℝ) (hA : 0 ≤ A) (hγ : γ < c) :
    ∀ᶠ d : ℕ in atTop, (A * d + B) * (2 : ℝ) ^ (-(c * d - c0)) ≤ (2 : ℝ) ^ (-(γ * d)) := by
  set δ := c - γ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set r : ℝ := (2 : ℝ) ^ δ with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hδ0
  have t1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr1
  have t0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hr1
  have hE : 0 < (2 : ℝ) ^ c0 := by positivity
  set e1 := 1 / (2 * ((2 : ℝ) ^ c0 * (A + 1))) with he1
  set e0 := 1 / (2 * ((2 : ℝ) ^ c0 * (|B| + 1))) with he0
  have he1p : 0 < e1 := by rw [he1]; have := abs_nonneg B; positivity
  have he0p : 0 < e0 := by rw [he0]; have := abs_nonneg B; positivity
  filter_upwards [(tendsto_order.1 t1).2 e1 he1p, (tendsto_order.1 t0).2 e0 he0p] with d h1 h0
  have hrd : 0 < r ^ d := by positivity
  simp only [pow_one, pow_zero] at h1 h0
  rw [div_lt_iff₀ hrd] at h1 h0
  have hrd' : r ^ d = (2 : ℝ) ^ (δ * d) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hkey : (A * d + B) * (2 : ℝ) ^ c0 ≤ r ^ d := by
    have hB := le_abs_self B
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have i1 : (2 : ℝ) ^ c0 * (A + 1) * d ≤ r ^ d / 2 := by
      have : (2 : ℝ) ^ c0 * (A + 1) * (e1 * r ^ d) = r ^ d / 2 := by
        rw [he1]; field_simp
      calc (2 : ℝ) ^ c0 * (A + 1) * d ≤ (2 : ℝ) ^ c0 * (A + 1) * (e1 * r ^ d) := by
            apply mul_le_mul_of_nonneg_left h1.le; positivity
        _ = _ := this
    have i0 : (2 : ℝ) ^ c0 * (|B| + 1) * 1 ≤ r ^ d / 2 := by
      have : (2 : ℝ) ^ c0 * (|B| + 1) * (e0 * r ^ d) = r ^ d / 2 := by
        rw [he0]; field_simp
      calc (2 : ℝ) ^ c0 * (|B| + 1) * 1 ≤ (2 : ℝ) ^ c0 * (|B| + 1) * (e0 * r ^ d) := by
            apply mul_le_mul_of_nonneg_left h0.le; have := abs_nonneg B; positivity
        _ = _ := this
    nlinarith [abs_nonneg B]
  have hsplit : (2 : ℝ) ^ (-(c * d - c0)) = (2 : ℝ) ^ c0 * (2 : ℝ) ^ (-(c * d)) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hfin : (2 : ℝ) ^ (δ * d) * (2 : ℝ) ^ (-(c * d)) = (2 : ℝ) ^ (-(γ * d)) := by
    rw [← Real.rpow_add (by norm_num), hδ]; ring_nf
  rw [hsplit, ← mul_assoc, ← hfin, ← hrd']
  exact mul_le_mul_of_nonneg_right hkey (by positivity)

end Prob
