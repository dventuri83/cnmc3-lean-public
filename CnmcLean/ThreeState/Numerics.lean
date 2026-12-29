/-
# Lemma D.13: the numerical inequalities (N1)–(N8)

`numerics` is Lemma D.13 as it is written in the paper: `n ≥ 1536` is real, `m = 2^n`, and the
parameters are those of Notation D.1. The lemmas before it prove the inequalities in the variable
`x = m^{1/128} ≥ 4096`, with `l = ln m`.
-/
import CnmcLean.ThreeState.GoodEvents

open Finset

set_option maxRecDepth 10000

namespace Cnmc

namespace ThreeState

lemma inv_pow_le {x : ℝ} (hx : 4096 ≤ x) (a d : ℕ) {c : ℝ} (hc : c ≤ 4096 ^ d) :
    c * (x ^ (a + d))⁻¹ ≤ (x ^ a)⁻¹ := by
  have hx0 : 0 < x := by linarith
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_pow_le hx a d hc

/-- `y_abs = 3ν^* + 6 max{e² p r₁, h a₂} + z̄`. -/
noncomputable def pYabs (x l : ℝ) : ℝ := 3 * pNu x + pY3 x l + pZ x l

/-- `v_h > m`, and `η_h = m/v_h` is small, (N1). -/
lemma pVh_ge {x : ℝ} (hx : 4096 ≤ x) : 12 * x ^ 280 ≤ pVh x := by
  have hx0 : 0 < x := by linarith
  rw [pVh_eq]
  calc 12 * x ^ 280 = 12 * x ^ 132 * x ^ 148 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pLam_ge hx) (by positivity)

section X

variable {x l : ℝ} (hx : 4096 ≤ x)

include hx

lemma pA1_le : pA1 x ≤ 3 * x ^ 128 := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have h2 : 100 * x ^ 0 ≤ x ^ (0 + 128) := mul_pow_le hx 0 128 (by norm_num)
  norm_num at h2
  unfold pA1; nlinarith

lemma pNu_le : pNu x ≤ 18 * x ^ 136 := by
  have hx0 : 0 < x := by linarith
  calc pNu x ≤ 18 * x ^ 132 * x ^ 4 := mul_le_mul_of_nonneg_right (pLam_le hx) (by positivity)
    _ = _ := by ring

lemma pNu_ge : x ^ 128 ≤ pNu x := by
  have hx0 : 0 < x := by linarith
  have h1 : 1 * x ^ 128 ≤ x ^ (128 + 8) := mul_pow_le hx 128 8 (by norm_num)
  norm_num at h1
  have h2 : 0 < x ^ 136 := by positivity
  calc x ^ 128 ≤ 12 * x ^ 132 * x ^ 4 := by
        rw [show 12 * x ^ 132 * x ^ 4 = 12 * x ^ 136 by ring]; linarith
    _ ≤ pNu x := mul_le_mul_of_nonneg_right (pLam_ge hx) (by positivity)

lemma eta_le : (x ^ 144)⁻¹ * x ^ 128 / pNu x ≤ (x ^ 144)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have h1 := pNu_ge hx
  have h2 : 0 < x ^ 128 := by positivity
  rw [div_le_iff₀ (h2.trans_le h1)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma num2 : x ^ 240 / 2 ≤ (1 - (x ^ 4)⁻¹) * x ^ 240 - pLam x - 3 * x ^ 226 := by
  have hx0 : 0 < x := by linarith
  have h1 := pLam_le hx
  have h2 : 4 * (x ^ 4)⁻¹ ≤ 1 := by simpa using inv_pow_le hx 0 4 (c := 4) (by norm_num)
  have h3 : 144 * x ^ 132 ≤ x ^ (132 + 108) := mul_pow_le hx 132 108 (by norm_num)
  have h4 : 24 * x ^ 226 ≤ x ^ (226 + 14) := mul_pow_le hx 226 14 (by norm_num)
  norm_num at h3 h4
  have h5 : 0 < x ^ 240 := by positivity
  have h6 : 4 * (x ^ 4)⁻¹ * x ^ 240 ≤ 1 * x ^ 240 := mul_le_mul_of_nonneg_right h2 h5.le
  linarith

lemma num3 {X : ℝ} (hX : x ^ 240 / 2 ≤ X) :
    (1 + (x ^ 4)⁻¹) * ((x ^ 8)⁻¹ * X) / 2 ≤ (x ^ 8)⁻¹ * X - pLam x := by
  have hx0 : 0 < x := by linarith
  have h1 := pLam_le hx
  have h2 : 100 * (x ^ 4)⁻¹ ≤ 1 := by simpa using inv_pow_le hx 0 4 (c := 100) (by norm_num)
  have h4 : 3600 * x ^ 132 ≤ x ^ (132 + 100) := mul_pow_le hx 132 100 (by norm_num)
  norm_num at h4
  have h5 : x ^ 232 / 2 ≤ (x ^ 8)⁻¹ * X := by
    calc x ^ 232 / 2 = (x ^ 8)⁻¹ * (x ^ 240 / 2) := by
          rw [show x ^ 240 = x ^ 8 * x ^ 232 by rw [← pow_add]]; field_simp
      _ ≤ _ := by gcongr
  have h0 : 0 < x ^ 232 := by positivity
  generalize (x ^ 8)⁻¹ * X = Y at *
  have hY : 0 ≤ Y := by linarith
  have h6 := mul_le_mul_of_nonneg_right h2 hY
  linarith

/-- (N4), with `σ = δ + δ₃ + η_h`, as in the paper: the first denominator is at least `1 - σ`, and
`1/v_h` and `1/ν^*` are at most `δ/1000`. -/
lemma num4 :
    ((x ^ 4)⁻¹ + pD3 x + (x ^ 144)⁻¹ * x ^ 128 / pNu x ≤ 1.01 * (x ^ 4)⁻¹ ∧
      1.01 * (x ^ 4)⁻¹ ≤ 1 / 1000) ∧
    (1 + 2 * (x ^ 4)⁻¹) / ((1 - (x ^ 4)⁻¹ - pD3 x) * (1 - (x ^ 144)⁻¹ * x ^ 128 / pNu x)) ≤
      1 + 3.1 * (x ^ 4)⁻¹ ∧
    ((2 + 1 / pVh x) * (4 / 3 * (x ^ 4)⁻¹) + 1 / pNu x) / (1 - (x ^ 4)⁻¹ - pD3 x) ≤
      2.69 * (x ^ 4)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hd0 : 0 < (x ^ 4)⁻¹ := by positivity
  have h1 : 2000 * (x ^ 4)⁻¹ ≤ 1 := by simpa using inv_pow_le hx 0 4 (c := 2000) (by norm_num)
  have h3 : 84000 * (x ^ 6)⁻¹ ≤ (x ^ 4)⁻¹ := inv_pow_le hx 4 2 (by norm_num)
  have h4 : 1000 * (x ^ 144)⁻¹ ≤ (x ^ 4)⁻¹ := inv_pow_le hx 4 140 (by norm_num)
  have h5 : 1000 * (x ^ 128)⁻¹ ≤ (x ^ 4)⁻¹ := inv_pow_le hx 4 124 (by norm_num)
  have hc0 := pD3_nonneg hx
  have hc := pD3_le hx
  have he := eta_le hx
  have h128 : 0 < x ^ 128 := by positivity
  have hν := pNu_ge hx
  have he0 : 0 ≤ (x ^ 144)⁻¹ * x ^ 128 / pNu x := by
    have := h128.trans_le hν
    positivity
  have hν1 : 1 / pNu x ≤ (x ^ 128)⁻¹ := by rw [one_div]; exact inv_anti₀ h128 hν
  have hv1 : 1 / pVh x ≤ (x ^ 128)⁻¹ := by
    rw [one_div]
    refine inv_anti₀ h128 (hν.trans ?_)
    exact le_mul_of_one_le_right (h128.trans_le hν).le (one_le_pow₀ (by linarith))
  generalize (x ^ 144)⁻¹ * x ^ 128 / pNu x = e at *
  generalize 1 / pNu x = b at *
  generalize 1 / pVh x = v at *
  generalize (x ^ 4)⁻¹ = d at *
  generalize pD3 x = c at *
  have hσ : d + c + e ≤ 1.01 * d := by linarith
  refine ⟨⟨hσ, by linarith⟩, ?_, ?_⟩
  · have hden : 1 - 1.01 * d ≤ (1 - d - c) * (1 - e) := by
      have : 0 ≤ (d + c) * e := by positivity
      linarith
    rw [div_le_iff₀ ((by linarith : 0 < 1 - 1.01 * d).trans_le hden)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hden (by linarith))
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    have k1 : v * (4 / 3 * d) ≤ 1 / 1000 * (4 / 3 * d) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have k2 : 2.69 * d * (1 - 1.01 * d) ≤ 2.69 * d * (1 - d - c) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

lemma num5 (hl1 : 1 ≤ l) :
    max (Real.exp 2 * (x ^ 144)⁻¹ * x ^ 192) (6 * x ^ 64 * l) ≤ 6 * x ^ 64 * l := by
  have hx0 : 0 < x := by linarith
  refine max_le ?_ le_rfl
  calc Real.exp 2 * (x ^ 144)⁻¹ * x ^ 192 = Real.exp 2 * x ^ 48 := by
        rw [show x ^ 192 = x ^ 144 * x ^ 48 by rw [← pow_add]]; field_simp
    _ ≤ 8 * x ^ 48 := by gcongr; exact exp_two_le
    _ ≤ x ^ (48 + 16) := mul_pow_le hx 48 16 (by norm_num)
    _ ≤ 6 * x ^ 64 * l := by
        have : 0 < x ^ 64 := by positivity
        norm_num; nlinarith

lemma pYabs_le (hl : 6 * l ≤ x ^ 2) (hl0 : 0 ≤ l) : pYabs x l ≤ 5 * x ^ 225 := by
  have e1 := pNu_le hx
  have e2 := pY3_le hx hl hl0
  have e3 := pZ_le hx hl
  have e4 : 108 * x ^ 136 ≤ x ^ (136 + 89) := mul_pow_le hx 136 89 (by norm_num)
  have e5 : 12 * x ^ 196 ≤ x ^ (196 + 29) := mul_pow_le hx 196 29 (by norm_num)
  norm_num at e4 e5
  unfold pYabs; linarith

lemma num6 (hl : 6 * l ≤ x ^ 2) (hl0 : 0 ≤ l) :
    (pYabs x l + 2) / ((x ^ 8)⁻¹ * (x ^ 240 / 2)) ≤ 0.01 * (x ^ 4)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have h2 : (x ^ 8)⁻¹ * (x ^ 240 / 2) = x ^ 232 / 2 := by
    rw [show x ^ 240 = x ^ 8 * x ^ 232 by rw [← pow_add]]; field_simp
  rw [h2, div_le_iff₀ (by positivity)]
  have h5 : 0.01 * (x ^ 4)⁻¹ * (x ^ 232 / 2) = x ^ 228 / 200 := by
    rw [show x ^ 232 = x ^ 4 * x ^ 228 by rw [← pow_add]]; field_simp; norm_num
  have h6 : 2000 * x ^ 225 ≤ x ^ (225 + 3) := mul_pow_le hx 225 3 (by norm_num)
  have h7 : 8 * x ^ 0 ≤ x ^ (0 + 225) := mul_pow_le hx 0 225 (by norm_num)
  norm_num at h6 h7
  rw [h5]; linarith [pYabs_le hx hl hl0]

lemma num7 (hl : 6 * l ≤ x ^ 2) :
    (3 * x ^ 128 + x + 1) * Real.log 2 + l ≤ 16 / 9 * (1 - 2 * (x ^ 4)⁻¹) * pA1 x := by
  have hx0 : 0 < x := by linarith
  have h1 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : 100 * (x ^ 4)⁻¹ ≤ 1 := by simpa using inv_pow_le hx 0 4 (c := 100) (by norm_num)
  have h3 : 100 * x ^ 1 ≤ x ^ (1 + 127) := mul_pow_le hx 1 127 (by norm_num)
  have h4 : 100 * x ^ 2 ≤ x ^ (2 + 126) := mul_pow_le hx 2 126 (by norm_num)
  norm_num at h3 h4
  have h5 : 0 < x ^ 128 := by positivity
  have h6 : 0 ≤ pA1 x := by unfold pA1; positivity
  calc _ ≤ 1.5 * pA1 x := by
        unfold pA1
        have h7 : x * Real.log 2 ≤ x ^ 128 / 100 * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h8 : x ^ 128 * 0.69 ≤ x ^ 128 * Real.log 2 :=
          mul_le_mul_of_nonneg_left h1.le h5.le
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h6

end X

/-- (N8), with `u = m^{-1/384}`, so that `|ℳ| = x = u^{-3}`, `τ^{1/3} = u^8`, `δ = u^12`: the
numerator is `u^5 + 5.4u^9 + 5.9q u^9`, and the denominator is `1 - 2.7u^9`. -/
lemma num8 {x u q : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 16) (hxu : x * u ^ 3 = 1) (hq : 0 ≤ q) :
    x * (2.7 * (x ^ 4)⁻¹) < 1 ∧
    x * (u ^ 8 + (q + 2) * (2.7 * (x ^ 4)⁻¹) + q * (3.2 * (x ^ 4)⁻¹)) /
        (1 - x * (2.7 * (x ^ 4)⁻¹)) ≤ 2 * u ^ 5 + 6 * q * u ^ 9 := by
  have hx : x = (u ^ 3)⁻¹ := eq_inv_of_mul_eq_one_left hxu
  have h4 : (x ^ 4)⁻¹ = u ^ 12 := by rw [hx, inv_pow, inv_inv, ← pow_mul]
  have hden : x * (2.7 * (x ^ 4)⁻¹) = 2.7 * u ^ 9 := by rw [h4, hx]; field_simp
  have hnum : x * (u ^ 8 + (q + 2) * (2.7 * (x ^ 4)⁻¹) + q * (3.2 * (x ^ 4)⁻¹)) =
      u ^ 5 * (1 + 5.4 * u ^ 4) + q * (u ^ 9 * 5.9) := by
    rw [h4, hx]; field_simp; ring
  have p9 : u ^ 9 ≤ (1 / 16) ^ 9 := pow_le_pow_left₀ hu.le hu1 9
  have p4 : u ^ 4 ≤ (1 / 16) ^ 4 := pow_le_pow_left₀ hu.le hu1 4
  norm_num at p9 p4
  have hpos : 0 < 1 - 2.7 * u ^ 9 := by linarith
  refine ⟨by rw [hden]; linarith, ?_⟩
  rw [hden, hnum, div_le_iff₀ hpos]
  have k1 : 1 + 5.4 * u ^ 4 ≤ 2 * (1 - 2.7 * u ^ 9) := by linarith
  have k2 : (5.9 : ℝ) ≤ 6 * (1 - 2.7 * u ^ 9) := by linarith
  calc _ ≤ u ^ 5 * (2 * (1 - 2.7 * u ^ 9)) + q * (u ^ 9 * (6 * (1 - 2.7 * u ^ 9))) := by gcongr
    _ = _ := by ring

/-- **Lemma D.13**, as it is written in the paper: (N1)–(N8) for every real `n ≥ 1536`. -/
theorem numerics (n : ℝ) (hn : 1536 ≤ n) :
    let m : ℝ := 2 ^ n
    -- Notation D.1
    let p : ℝ := m ^ (-(9 / 8) : ℝ)
    let δ : ℝ := m ^ (-(1 / 32) : ℝ)
    let τ : ℝ := m ^ (-(1 / 16) : ℝ)
    let δbal : ℝ := 4 / 3 * δ
    let K : ℝ := m ^ (1 / 128 : ℝ)
    let a₁ : ℝ := (3 * m + 5) * Real.log 2
    let Λ : ℝ := 6 * a₁ / δ
    let ν : ℝ := Λ / δ
    let vh : ℝ := ν / p
    let r₁ : ℝ := (1 + δ) * p * m ^ 3 + Λ
    let h : ℝ := 6 * m ^ (1 / 2 : ℝ) * Real.log m
    let r₂ : ℝ := 3 * m ^ (113 / 64 : ℝ)
    let a₂ : ℝ := Real.log (m * 2 ^ (3 * m) * m ^ (3 * m))
    -- the other quantities of Lemma D.13
    let r₀ : ℝ := m ^ (15 / 8 : ℝ) / 2
    let δ₃ : ℝ := 2 * (Λ + r₂) / (τ * r₀)
    let ηh : ℝ := p * m / ν
    let Z : ℝ := 3 * Real.exp 2 * p * m ^ 2 * (ν / p) ^ (1 / 3 : ℝ) +
      3 * √(6 * Real.log m) * m ^ (7 / 4 : ℝ)
    let Yabs : ℝ := 3 * ν + 6 * max (Real.exp 2 * p * r₁) (h * a₂) + Z
    let θ₂ : ℝ := (Yabs + 2) / (τ * r₀)
    -- (N1)
    (a₁ ≤ 3 * m ∧ Λ ≤ 18 * m ^ (33 / 32 : ℝ) ∧ m ≤ ν ∧ ν ≤ 18 * m ^ (17 / 16 : ℝ) ∧
      ηh ≤ m ^ (-(9 / 8) : ℝ)) ∧
    -- (N2)
    r₀ ≤ (1 - δ) * p * m ^ 3 - Λ - r₂ ∧
    -- (N3)
    (∀ X : ℝ, r₀ ≤ X → (1 + δ) * (τ * X) / 2 ≤ τ * X - Λ) ∧
    -- (N4)
    ((δ + δ₃ + ηh ≤ 1.01 * δ ∧ 1.01 * δ ≤ 1 / 1000) ∧
      (1 + 2 * δ) / ((1 - δ - δ₃) * (1 - ηh)) ≤ 1 + 3.1 * δ ∧
      ((2 + 1 / vh) * δbal + 1 / ν) / (1 - δ - δ₃) ≤ 2.69 * δ) ∧
    -- (N5)
    max (Real.exp 2 * p * m ^ (3 / 2 : ℝ)) (6 * m ^ (1 / 2 : ℝ) * Real.log m) ≤ h ∧
    -- (N6)
    θ₂ ≤ 0.01 * δ ∧
    -- (N7)
    (3 * m + K + 1) * Real.log 2 + Real.log m ≤ 16 / 9 * (1 - 2 * δ) * a₁ ∧
    -- (N8)
    ∀ q : ℝ, 0 ≤ q →
      K * (τ ^ (1 / 3 : ℝ) + (q + 2) * (2.7 * δ) + q * (3.2 * δ)) / (1 - K * (2.7 * δ)) ≤
        2 * m ^ (-(5 / 384) : ℝ) + 6 * q * m ^ (-(3 / 128) : ℝ) := by
  intro m p δ τ δbal K a₁ Λ ν vh r₁ h r₂ a₂ r₀ δ₃ ηh Z Yabs θ₂
  -- the variable `x`
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = 2 ^ (n / 128) := ⟨_, rfl⟩
  have hx : 4096 ≤ x := by
    calc (4096 : ℝ) = 2 ^ (12 : ℝ) := by norm_num
      _ ≤ x := by rw [hxdef]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hx0 : 0 < x := by linarith
  have hm : m = x ^ 128 := by
    change (2 : ℝ) ^ n = _
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have hm0 : 0 < m := by rw [hm]; positivity
  have hpos : ∀ (r : ℝ) (k : ℕ), 128 * r = k → m ^ r = x ^ k := by
    intro r k hk
    rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast x k, ← hk]
    norm_num
  have hneg : ∀ (r : ℝ) (k : ℕ), 128 * r = k → m ^ (-r) = (x ^ k)⁻¹ := by
    intro r k hk; rw [Real.rpow_neg hm0.le, hpos r k hk]
  obtain ⟨l, hl'⟩ : ∃ l : ℝ, l = Real.log m := ⟨_, rfl⟩
  have hlx : l = 128 * Real.log x := by rw [hl', hm, Real.log_pow]; norm_num
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  have hlog2 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hl1 : 1 ≤ l := by rw [hlx]; linarith
  have hl0 : 0 ≤ l := by linarith
  have hl : 6 * l ≤ x ^ 2 := by rw [hlx]; nlinarith
  -- the parameters in the variable `x`
  have ep : p = (x ^ 144)⁻¹ := hneg _ _ (by norm_num)
  have eδ : δ = (x ^ 4)⁻¹ := hneg _ _ (by norm_num)
  have eτ : τ = (x ^ 8)⁻¹ := hneg _ _ (by norm_num)
  have eK : K = x := (hpos (1 / 128) 1 (by norm_num)).trans (pow_one x)
  have e1 : a₁ = pA1 x := by change (3 * m + 5) * Real.log 2 = _; rw [hm]; rfl
  have eΛ : Λ = pLam x := by
    change 6 * a₁ / δ = _; rw [e1, eδ, div_inv_eq_mul]; rfl
  have eν : ν = pNu x := by change Λ / δ = _; rw [eΛ, eδ, div_inv_eq_mul]; rfl
  have epm : p * m ^ 3 = x ^ 240 := by rw [ep, hm]; field_simp
  have eT0 : r₁ = pR1 x := by
    change (1 + δ) * p * m ^ 3 + Λ = _; rw [mul_assoc, epm, eδ, eΛ]; rfl
  have eh : h = 6 * x ^ 64 * l := by
    change 6 * m ^ (1 / 2 : ℝ) * Real.log m = _; rw [hpos (1 / 2) 64 (by norm_num), hl']
  have eT2 : r₂ = 3 * x ^ 226 := by
    change 3 * m ^ (113 / 64 : ℝ) = _; rw [hpos (113 / 64) 226 (by norm_num)]
  have eL3 : a₂ = pA2 x l := by
    change Real.log (m * 2 ^ (3 * m) * m ^ (3 * m)) = _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2) (3 * m), Real.log_rpow hm0 (3 * m), ← hl', hm]
    unfold pA2; ring
  have er : r₀ = x ^ 240 / 2 := by
    change m ^ (15 / 8 : ℝ) / 2 = _; rw [hpos (15 / 8) 240 (by norm_num)]
  have e3 : δ₃ = pD3 x := by change 2 * (Λ + r₂) / (τ * r₀) = _; rw [eΛ, eT2, eτ, er]; rfl
  have eη : ηh = (x ^ 144)⁻¹ * x ^ 128 / pNu x := by change p * m / ν = _; rw [ep, hm, eν]
  have eη' : ηh = x ^ 128 / pVh x := by rw [eη]; unfold pVh; field_simp
  have ev : vh = pVh x := by change ν / p = _; rw [eν, ep, div_inv_eq_mul]; rfl
  have eZ : Z = pZ x l := by
    change 3 * Real.exp 2 * p * m ^ 2 * (ν / p) ^ (1 / 3 : ℝ) +
      3 * √(6 * Real.log m) * m ^ (7 / 4 : ℝ) = _
    rw [hpos (7 / 4) 224 (by norm_num), ← hl', ep, eν, hm, div_inv_eq_mul]; rfl
  have eY : Yabs = pYabs x l := by
    change 3 * ν + 6 * max (Real.exp 2 * p * r₁) (h * a₂) + Z = _
    rw [eν, ep, eT0, eh, eL3, eZ, mul_assoc (Real.exp 2)]; rfl
  have e2 : θ₂ = (pYabs x l + 2) / ((x ^ 8)⁻¹ * (x ^ 240 / 2)) := by
    change (Yabs + 2) / (τ * r₀) = _; rw [eY, eτ, er]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, hm]; exact pA1_le hx
  · rw [eΛ, hpos (33 / 32) 132 (by norm_num)]; exact pLam_le hx
  · rw [eν, hm]; exact pNu_ge hx
  · rw [eν, hpos (17 / 16) 136 (by norm_num)]; exact pNu_le hx
  · rw [eη, hneg (9 / 8) 144 (by norm_num)]; exact eta_le hx
  · rw [mul_assoc, epm, er, eδ, eΛ, eT2]; exact num2 hx
  · intro X hX
    rw [er] at hX; rw [eδ, eτ, eΛ]; exact num3 hx hX
  · change ((δ + δ₃ + ηh ≤ 1.01 * δ ∧ 1.01 * δ ≤ 1 / 1000) ∧ _ ∧
      ((2 + 1 / vh) * (4 / 3 * δ) + 1 / ν) / (1 - δ - δ₃) ≤ 2.69 * δ)
    rw [eδ, e3, eη, ev, eν]; exact num4 hx
  · rw [hpos (3 / 2) 192 (by norm_num), hpos (1 / 2) 64 (by norm_num), ← hl', ep, eh]
    exact num5 hx hl1
  · rw [e2, eδ]; exact num6 hx hl hl0
  · rw [← hl', e1, eδ, eK, hm]; exact num7 hx hl
  · intro q hq
    obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = x ^ (-(1 / 3) : ℝ) := ⟨_, rfl⟩
    have hy : 0 < y := by rw [hydef]; exact Real.rpow_pos_of_pos hx0 _
    have hxy : x * y ^ 3 = 1 := by
      rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num [Real.rpow_neg_one]
      exact mul_inv_cancel₀ hx0.ne'
    have hy1 : y ≤ 1 / 16 := by
      by_contra hlt
      push Not at hlt
      have h1 : (1 / 16 : ℝ) ^ 3 < y ^ 3 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
      have h2 : 0 < y ^ 3 := by positivity
      nlinarith
    have hyp : ∀ (r : ℝ) (k : ℕ), 384 * r = k → m ^ (-r) = y ^ k := by
      intro r k hk
      rw [hm, hydef, ← Real.rpow_natCast x, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hx0.le, ← hk]
      congr 1; push_cast; ring
    have hτ : τ ^ (1 / 3 : ℝ) = y ^ 8 := by
      change (m ^ (-(1 / 16) : ℝ)) ^ (1 / 3 : ℝ) = _
      rw [hyp (1 / 16) 24 (by norm_num), show y ^ 24 = (y ^ 8) ^ 3 by ring,
        ← Real.rpow_natCast (y ^ 8) 3, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hτ, eK, eδ, hyp (5 / 384) 5 (by norm_num), hyp (3 / 128) 9 (by norm_num)]
    exact (num8 hy hy1 hxy hq).2

end ThreeState

end Cnmc
