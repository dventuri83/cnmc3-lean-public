/-
# The inequalities of the chain hold for all large `d`

`γ` is half the smallest of the rates at which the error terms decay; every error term is at most
`g d = 2^{-γd}` for all large `d`.
-/
import Pseudorandom.Li51.Bounds

open Finset Filter Cnmc Cnmc.Explicit AdvCB

namespace Prob

namespace Li51

lemma ev_exp_of {q : ℕ → ℝ} {r c γ : ℝ} (hγ : γ < r) (hq : ∀ d : ℕ, r * d - c ≤ q d) :
    ∀ᶠ d : ℕ in atTop, (2 : ℝ) ^ (-(q d)) ≤ (2 : ℝ) ^ (-(γ * d)) := by
  filter_upwards [ev_poly_exp (A := 0) (B := 1) c le_rfl hγ] with d hd
  simp only [zero_mul, zero_add, one_mul] at hd
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hq d])).trans hd

noncomputable def ru : ℝ := rb / (8 * Ku)
noncomputable def rcd : ℝ := ST_prime_field_eps βc / 2 * (βc * ((2 : ℝ) / 3) ^ (lvI + 1) / KC)
noncomputable def rC : ℝ := β44 / KC

/-- Half the smallest rate. -/
noncomputable def γ : ℝ :=
  min (min (min (1 / 100) (1 / 1000)) (min ru (rb / 25))) (min (min (rb / 100) rcd) (min rC (1 / 25)))
    / 2

lemma Ku_pos' : (0 : ℝ) < Ku := by exact_mod_cast Ku_pos
lemma ru_pos : 0 < ru := by unfold ru; have := rb_pos; have := Ku_pos'; positivity
lemma rcd_pos : 0 < rcd := by
  unfold rcd; have := pos_ST_prime_field_eps βc βc_pos; have := βc_pos; have := KC_pos'; positivity
lemma rC_pos : 0 < rC := by unfold rC; have := β44_pos; have := KC_pos'; positivity

lemma min_pos : 0 < min (min (min (1 / 100 : ℝ) (1 / 1000)) (min ru (rb / 25)))
    (min (min (rb / 100) rcd) (min rC (1 / 25))) := by
  have := rb_pos; have := ru_pos; have := rcd_pos; have := rC_pos
  simp only [lt_min_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | assumption | positivity | norm_num

lemma γ_pos : 0 < γ := by unfold γ; have := min_pos; positivity

lemma γ_lt {r : ℝ} (hr : min (min (min (1 / 100 : ℝ) (1 / 1000)) (min ru (rb / 25)))
    (min (min (rb / 100) rcd) (min rC (1 / 25))) ≤ r) : γ < r := by
  unfold γ; have := min_pos; linarith

/-- The common bound of the error terms. -/
noncomputable def g (d : ℕ) : ℝ := (2 : ℝ) ^ (-(γ * d))

/-! ### Lower bounds on the exponents -/

lemma uu_ge' (d : ℕ) : ru * d - 2 ≤ uu d := by
  have h1 := uu_ge d; have h2 := rh_ge d; have h3 := bb_ge d
  have hK : (1 : ℝ) ≤ Ku := by exact_mod_cast Ku_pos
  have hKp := Ku_pos'
  have e : ru * d = (rb * d) / (8 * Ku) := by unfold ru; ring
  rw [e]
  have : ((bb d : ℝ) + 1) / 8 - 1 ≥ rb * d / 8 - 1 := by linarith
  have h4 : (rh d : ℝ) / Ku ≥ (rb * d / 8 - 1) / Ku := div_le_div_of_nonneg_right (by linarith) hKp.le
  have h5 : (rb * d / 8 - 1) / Ku = rb * d / (8 * Ku) - 1 / Ku := by field_simp
  have h6 : 1 / (Ku : ℝ) ≤ 1 := by rw [div_le_one hKp]; exact hK
  linarith

lemma Xuh_ge (d : ℕ) : rb / 25 * d - 1 ≤
    uh d - (2 * ((lvA (m0 d) lvI : ℝ) + 1) -
      ((9 / 10 : ℝ) * (2 * ((lvA (m0 d) lvI : ℝ) + 1)) - ((bb d : ℝ) + 1) / 100)) := by
  have h1 := uh_ge d; have h3 := bb_ge d
  have : (lvA (m0 d) lvI : ℝ) = bb d := rfl
  rw [this]; linarith

lemma cd_ge (d : ℕ) : rcd * d - ST_prime_field_eps βc / 2 * (βc * ((2 : ℝ) / 3) ^ (lvI + 1) + 5) ≤
    ST_prime_field_eps βc / 2 * (βc * (((2 : ℝ) / 3) ^ (lvI + 1) * m0 d) - 5) := by
  have hm := m0_ge d
  have hε := pos_ST_prime_field_eps βc βc_pos
  have hb := βc_pos
  have hp : (0 : ℝ) < ((2 : ℝ) / 3) ^ (lvI + 1) := by positivity
  have hK := KC_pos'
  have e : rcd * d = ST_prime_field_eps βc / 2 * (βc * ((2 : ℝ) / 3) ^ (lvI + 1) * (d / KC)) := by
    unfold rcd; ring
  rw [e]
  have : βc * ((2 : ℝ) / 3) ^ (lvI + 1) * ((d : ℝ) / KC - 1) ≤
      βc * ((2 : ℝ) / 3) ^ (lvI + 1) * m0 d := mul_le_mul_of_nonneg_left hm (by positivity)
  nlinarith

lemma C_ge (d : ℕ) : rC * d - β44 ≤ β44 * m0 d := by
  have hm := m0_ge d; have := β44_pos; have hK := KC_pos'
  have e : rC * d = β44 * (d / KC) := by unfold rC; ring
  rw [e]; nlinarith

/-! ### The error terms -/

lemma ev_g1 : ∀ᶠ d : ℕ in atTop, (2 : ℝ) ^ (-((d : ℝ) / 100)) ≤ g d :=
  ev_exp_of (r := 1 / 100) (c := 0) (γ_lt (by simp only [min_le_iff]; norm_num))
    (fun d => by ring_nf; rfl)

lemma ev_g2 : ∀ᶠ d : ℕ in atTop, (2 : ℝ) ^ (-((d : ℝ) / 1000)) ≤ g d :=
  ev_exp_of (r := 1 / 1000) (c := 0) (γ_lt (by simp only [min_le_iff]; norm_num))
    (fun d => by ring_nf; rfl)

lemma ev_gu : ∀ᶠ d : ℕ in atTop, (2 : ℝ) ^ (-(uu d : ℝ)) ≤ g d :=
  ev_exp_of (γ_lt (by simp only [min_le_iff, le_refl, true_or, or_true])) uu_ge'

lemma ev_gX : ∀ᶠ d : ℕ in atTop,
    (2 : ℝ) ^ (2 * ((lvA (m0 d) lvI : ℝ) + 1) -
      ((9 / 10 : ℝ) * (2 * ((lvA (m0 d) lvI : ℝ) + 1)) - ((bb d : ℝ) + 1) / 100)) *
      (2 : ℝ) ^ (-(uh d : ℝ)) ≤ g d := by
  filter_upwards [ev_exp_of (γ_lt (by simp only [min_le_iff, le_refl, true_or, or_true])) Xuh_ge]
    with d hd
  rw [← Real.rpow_add two_pos]
  unfold g; convert hd using 2; ring

lemma ev_ge1 : ∀ᶠ d : ℕ in atTop, (2 : ℝ) ^ (-(((bb d : ℝ) + 1) / 100)) ≤ g d :=
  ev_exp_of (r := rb / 100) (c := 0) (γ_lt (by simp only [min_le_iff, le_refl, true_or, or_true]))
    (fun d => by have := bb_ge d; linarith)

lemma ev_gcd : ∀ᶠ d : ℕ in atTop, (2 : ℝ) ^ (-(ST_prime_field_eps βc / 2 *
    (βc * (((2 : ℝ) / 3) ^ (lvI + 1) * m0 d) - 5))) ≤ g d :=
  ev_exp_of (γ_lt (by simp only [min_le_iff, le_refl, true_or, or_true])) cd_ge

lemma ev_gC : ∀ᶠ d : ℕ in atTop, (2 : ℝ) ^ (-(β44 * m0 d)) ≤ g d :=
  ev_exp_of (γ_lt (by simp only [min_le_iff, le_refl, true_or, or_true])) C_ge

/-- The bound of `Dd_le`, which does not depend on the choice of the primes, is at most `g d`. -/
lemma ev_gD : ∀ᶠ d : ℕ in atTop,
    ((1 / 2) * d + 13 / 2) * (2 : ℝ) ^ (-((1 / 25 : ℝ) * d - 2)) ≤ g d :=
  ev_poly_exp (A := 1 / 2) (B := 13 / 2) (c := 1 / 25) 2 (by norm_num)
    (γ_lt (by simp only [min_le_iff, le_refl, true_or, or_true]))

lemma ev_gK (K : ℝ) : ∀ᶠ d : ℕ in atTop, K * g d ≤ (2 : ℝ) ^ (-(γ / 2 * d)) := by
  filter_upwards [ev_poly_exp (A := 0) (B := K) (c := γ) 0 le_rfl (by linarith [γ_pos] :
    γ / 2 < γ)] with d hd
  simp only [zero_mul, zero_add, sub_zero] at hd; exact hd

lemma ev_g_small (K : ℝ) : ∀ᶠ d : ℕ in atTop, K * g d ≤ 1 := by
  filter_upwards [ev_poly_exp (A := 0) (B := K) (c := γ) 0 le_rfl γ_pos] with d hd
  simp only [zero_mul, zero_add, sub_zero, neg_zero, Real.rpow_zero] at hd; exact hd

/-! ### The linear inequalities -/

lemma ev_m44 : ∀ᶠ d : ℕ in atTop, m44 ≤ m0 d := by
  have hK := KC_pos'
  filter_upwards [ev_const_le (c := 1 / KC) (by positivity) (m44 + 1)] with d hd
  have := m0_ge d
  have : (m44 : ℝ) ≤ m0 d := by rw [one_div_mul_eq_div] at hd; linarith
  exact_mod_cast this

lemma ev_adv : ∀ᶠ d : ℕ in atTop, β44 * d / (2 * KC) ≤ β44 * m0 d := by
  have hK := KC_pos'; have hb := β44_pos
  filter_upwards [ev_const_le (c := 1 / (2 * KC)) (by positivity) 1] with d hd
  have hm := m0_ge d
  have e1 : β44 * d / (2 * KC) = β44 * ((d : ℝ) / KC - 1) + β44 * (1 - 1 / (2 * KC) * d) := by
    field_simp; ring
  rw [e1]
  have : β44 * ((d : ℝ) / KC - 1) ≤ β44 * m0 d := mul_le_mul_of_nonneg_left hm hb.le
  have : β44 * (1 - 1 / (2 * KC) * d) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)
  linarith

lemma ev_m0_lin {c c0 : ℝ} (hc : 0 < c) : ∀ᶠ d : ℕ in atTop, c0 ≤ c * m0 d := by
  have hK := KC_pos'
  filter_upwards [ev_const_le (c := c / KC) (by positivity) (c0 + c)] with d hd
  have hm := m0_ge d
  have : c * ((d : ℝ) / KC - 1) ≤ c * m0 d := mul_le_mul_of_nonneg_left hm hc.le
  have e : c / KC * d = c * ((d : ℝ) / KC - 1) + c := by ring
  linarith

lemma ev_kC : ∀ᶠ d : ℕ in atTop, 2 ≤ β44 * m0 d := ev_m0_lin β44_pos

lemma ev_hL : ∀ᶠ d : ℕ in atTop, 280 ≤ ((2 : ℝ) / 3) ^ (lvI + 1) * m0 d := ev_m0_lin (by positivity)

lemma ev_hLδ : ∀ᶠ d : ℕ in atTop, 20 ≤ βc * (((2 : ℝ) / 3) ^ (lvI + 1) * m0 d) := by
  filter_upwards [ev_m0_lin (c := βc * ((2 : ℝ) / 3) ^ (lvI + 1)) (c0 := 20)
    (by have := βc_pos; positivity)] with d hd
  linarith [mul_assoc βc (((2 : ℝ) / 3) ^ (lvI + 1)) (m0 d : ℝ)]

lemma ev_s7 : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ (d : ℝ) / 100 := by
  filter_upwards [ev_const_le (c := 1 / 100) (by norm_num) 1] with d hd; linarith

lemma bb1_le (d : ℕ) : (bb d : ℝ) + 1 ≤ d / 1000 + 5 := by
  have h1 := bb_le d; have h2 := m0_le d; have hK := KC_ge
  have : (d : ℝ) / KC ≤ d / 1000 := div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by norm_num) hK
  linarith

lemma ev_hb : ∀ᶠ d : ℕ in atTop, bb d + 1 ≤ d := by
  filter_upwards [ev_const_le (c := 999 / 1000) (by norm_num) 5] with d hd
  have := bb1_le d
  have : ((bb d + 1 : ℕ) : ℝ) ≤ d := by push_cast; linarith
  exact_mod_cast this

lemma ev_logd_uh : ∀ᶠ d : ℕ in atTop, Real.logb 2 d ≤ uh d := by
  have := rb_pos
  filter_upwards [ev_logb_le (c := rb / 8) (by positivity),
    ev_const_le (c := rb / 8) (by positivity) 1] with d h1 h2
  have := uh_ge d; have := bb_ge d
  linarith

lemma ev_logd_u : ∀ᶠ d : ℕ in atTop, Real.logb 2 d ≤ uu d := by
  have := ru_pos
  filter_upwards [ev_logb_le (c := ru / 2) (by positivity),
    ev_const_le (c := ru / 2) (by positivity) 2] with d h1 h2
  have := uu_ge' d
  linarith

lemma ev_u1 : ∀ᶠ d : ℕ in atTop, 1 ≤ uu d := by
  filter_upwards [ev_const_le ru_pos 3] with d hd
  have := uu_ge' d
  have : (1 : ℝ) ≤ uu d := by linarith
  exact_mod_cast this

lemma ev_rh1 : ∀ᶠ d : ℕ in atTop, 1 ≤ rh d := by
  have := rb_pos
  filter_upwards [ev_const_le (c := rb / 8) (by positivity) 2] with d hd
  have := rh_ge d; have := bb_ge d
  have : (1 : ℝ) ≤ rh d := by linarith
  exact_mod_cast this

lemma ev_cv : ∀ᶠ d : ℕ in atTop, ru / 2 * d ≤ uu d := by
  filter_upwards [ev_const_le (c := ru / 2) (by have := ru_pos; positivity) 2] with d hd
  have := uu_ge' d
  linarith

lemma ev_hkY : ∀ᶠ d : ℕ in atTop, (rh d : ℝ) + 2 * uh d ≤
    ((0.9 * (d : ℝ) - ((4 * hh d : ℕ) : ℝ) - (d : ℝ) / 100) - rh d - (d : ℝ) / 100) := by
  filter_upwards [ev_const_le (c := 1 / 4) (by norm_num) 5] with d hd
  have := rh_le d; have := uh_le d; have := bb1_le d; have := hh_le d
  push_cast
  linarith

lemma ev_hkx0 : ∀ᶠ d : ℕ in atTop, 2 + (rh d : ℝ) ≤
    ((0.9 * (d : ℝ) - 1 - (d : ℝ) / 1000) - m0 d - (d : ℝ) / 1000) - 1 - rh d -
      2 * ((bb d : ℝ) + 1) - (2 * (N : ℝ) * (2 * ((bb d : ℝ) + 1)) + uu d) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast N_pos
  filter_upwards [ev_const_le (c := 1 / 2) (by norm_num) (4 + 5 * (3 + 4 * (N : ℝ)) + 5)]
    with d hd
  have h1 := rh_le d; have h2 := uu_le d; have h3 := bb_le d; have h4 := m0_le d
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hKe : (KC : ℝ) = 1000 * N := by unfold KC; push_cast; ring
  have hm : (m0 d : ℝ) ≤ d / 1000 := by
    have : (d : ℝ) / KC ≤ d / 1000 := div_le_div_of_nonneg_left hd0 (by norm_num) KC_ge
    linarith
  have hb1 : (bb d : ℝ) + 1 ≤ d / KC + 5 := by linarith
  have hb0 : (0 : ℝ) ≤ (bb d : ℝ) + 1 := by positivity
  have hprod : ((bb d : ℝ) + 1) * (3 + 4 * N) ≤ 7 * d / 1000 + 5 * (3 + 4 * N) := by
    have : ((bb d : ℝ) + 1) * (3 + 4 * N) ≤ (d / KC + 5) * (3 + 4 * N) :=
      mul_le_mul_of_nonneg_right hb1 (by positivity)
    have : (d : ℝ) / KC * (3 + 4 * N) ≤ 7 * d / 1000 := by
      rw [hKe, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  nlinarith

/-! ### The lengths of the correlation breaker -/

lemma hkx0_nat (t ℓ u : ℕ) (hu : 1 ≤ u) (hℓ : 1 ≤ ℓ) :
    2 + ∑ i ∈ range (2 * ℓ), (2 + 4 * t) * (2 * (bB t ℓ u u i + 1)) + 6 * u + (1 + t) * u ≤
      2 + (48 * ℓ * (1 + t) * (6 * (150 * (1 + t)) ^ (2 * ℓ)) + 6) * u := by
  set K := 6 * (150 * (1 + t)) ^ (2 * ℓ) with hK
  have hK1 : 6 ≤ K := by rw [hK]; have := Nat.one_le_pow (2 * ℓ) (150 * (1 + t)) (by omega); omega
  set Q := nqL t ℓ u u 0
  have hQ : Q ≤ 3 * K * u := nq0_le t ℓ u hu
  have hs : ∑ i ∈ range (2 * ℓ), (2 + 4 * t) * (2 * (bB t ℓ u u i + 1)) ≤
      ∑ _i ∈ range (2 * ℓ), (2 + 4 * t) * Q := by
    refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    have hi' := mem_range.1 hi
    have h1 := two_bA_le t ℓ u u hi'
    have h2 := nqL_le_zero t ℓ u u hi'.le
    have : bB t ℓ u u i ≤ bA t ℓ u u i := by unfold bA; omega
    omega
  rw [sum_const, card_range, smul_eq_mul] at hs
  set M := ℓ * (1 + t) * K * u
  have h1 : 2 * ℓ * ((2 + 4 * t) * Q) ≤ 24 * M := by
    calc 2 * ℓ * ((2 + 4 * t) * Q) ≤ 2 * ℓ * ((2 + 4 * t) * (3 * K * u)) := by gcongr
      _ ≤ 24 * M := by
        have : 2 * ℓ * ((2 + 4 * t) * (3 * K * u)) = 12 * (ℓ * (1 + 2 * t) * K * u) := by ring
        rw [this]
        have : ℓ * (1 + 2 * t) * K * u ≤ 2 * M := by
          have : ℓ * (1 + 2 * t) * K * u ≤ ℓ * (2 * (1 + t)) * K * u := by gcongr; omega
          linarith [show ℓ * (2 * (1 + t)) * K * u = 2 * M by ring]
        omega
  have h2 : (1 + t) * u ≤ M := by
    have : 1 ≤ ℓ * K := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (1 + t) * u = 1 * ((1 + t) * u) := by ring
      _ ≤ (ℓ * K) * ((1 + t) * u) := Nat.mul_le_mul_right _ this
      _ = M := by ring
  have h3 : (48 * ℓ * (1 + t) * K + 6) * u = 48 * M + 6 * u := by ring
  rw [h3]; omega

lemma hny_nat (t ℓ u : ℕ) (hu : 1 ≤ u) :
    3 + 2 * ∑ i ∈ range (2 * ℓ), ((1 + t) * nqL t ℓ u u i +
      2 * (2 * (bA t ℓ u u i + 1) + t * (2 * (bA t ℓ u u i + 1))) + t * nqL t ℓ u u (i + 1)) +
      3 * u ≤ (48 * ℓ * (1 + t) * (6 * (150 * (1 + t)) ^ (2 * ℓ)) + 6) * u := by
  set K := 6 * (150 * (1 + t)) ^ (2 * ℓ) with hK
  set Q := nqL t ℓ u u 0
  have hQ : Q ≤ 3 * K * u := nq0_le t ℓ u hu
  have hs : ∑ i ∈ range (2 * ℓ), ((1 + t) * nqL t ℓ u u i +
      2 * (2 * (bA t ℓ u u i + 1) + t * (2 * (bA t ℓ u u i + 1))) + t * nqL t ℓ u u (i + 1)) ≤
      ∑ _i ∈ range (2 * ℓ), 4 * (1 + t) * Q := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.1 hi
    have h1 := (two_bA_le t ℓ u u hi').trans (nqL_le_zero t ℓ u u hi'.le)
    have h2 := nqL_le_zero t ℓ u u hi'.le
    have h3 := nqL_le_zero t ℓ u u (show i + 1 ≤ 2 * ℓ by omega)
    have e1 : (1 + t) * nqL t ℓ u u i ≤ (1 + t) * Q := Nat.mul_le_mul_left _ h2
    have e2 : t * (2 * (bA t ℓ u u i + 1)) ≤ t * Q := Nat.mul_le_mul_left _ h1
    have e3 : t * nqL t ℓ u u (i + 1) ≤ t * Q := Nat.mul_le_mul_left _ h3
    have : 4 * (1 + t) * Q = (1 + t) * Q + 2 * (Q + t * Q) + t * Q + Q := by ring
    omega
  rw [sum_const, card_range, smul_eq_mul] at hs
  set M := ℓ * (1 + t) * K * u
  have h1 : 2 * (2 * ℓ * (4 * (1 + t) * Q)) ≤ 48 * M := by
    calc 2 * (2 * ℓ * (4 * (1 + t) * Q)) ≤ 2 * (2 * ℓ * (4 * (1 + t) * (3 * K * u))) := by gcongr
      _ = 48 * M := by ring
  have h3 : (48 * ℓ * (1 + t) * K + 6) * u = 48 * M + 6 * u := by ring
  rw [h3]; omega

end Li51

end Prob
