/-
# [Li23, Lemma 5.1] for the explicit function `liCB`, and the family `liFam : CBFam liC liCv`
-/
import Pseudorandom.Li51.Eventual

open Finset Filter Cnmc Cnmc.Explicit AdvCB

namespace Prob

namespace Li51

/-- The constant in front of `2^{-γd}` in the total error. -/
noncomputable def Ktot : ℝ :=
  1 + 3 + 1 + 11 + 9 ^ ℓC * 7 + 1 + ((lvI : ℝ) + 1) * 2 ^ lvI * (ST_C : ℝ) + 2 ^ (lvI + 1) * 2

/-- The facts used for one `d`; they hold for all large `d` (`ev_good`). -/
structure Good (d : ℕ) : Prop where
  m44 : m44 ≤ m0 d
  adv : β44 * d / (2 * KC) ≤ β44 * m0 d
  kC : 2 ≤ β44 * m0 d
  hL : 280 ≤ ((2 : ℝ) / 3) ^ (lvI + 1) * m0 d
  hLδ : 20 ≤ βc * (((2 : ℝ) / 3) ^ (lvI + 1) * m0 d)
  s7 : (1 : ℝ) ≤ (d : ℝ) / 100
  hb : bb d + 1 ≤ d
  logd_uh : Real.logb 2 d ≤ uh d
  logd_u : Real.logb 2 d ≤ uu d
  u1 : 1 ≤ uu d
  rh1 : 1 ≤ rh d
  cv : ru / 2 * d ≤ uu d
  hkY : (rh d : ℝ) + 2 * uh d ≤
    ((0.9 * (d : ℝ) - ((4 * hh d : ℕ) : ℝ) - (d : ℝ) / 100) - rh d - (d : ℝ) / 100)
  hkx0 : 2 + (rh d : ℝ) ≤
    ((0.9 * (d : ℝ) - 1 - (d : ℝ) / 1000) - m0 d - (d : ℝ) / 1000) - 1 - rh d -
      2 * ((bb d : ℝ) + 1) - (2 * (N : ℝ) * (2 * ((bb d : ℝ) + 1)) + uu d)
  g1 : (2 : ℝ) ^ (-((d : ℝ) / 100)) ≤ g d
  g2 : (2 : ℝ) ^ (-((d : ℝ) / 1000)) ≤ g d
  gu : (2 : ℝ) ^ (-(uu d : ℝ)) ≤ g d
  gX : (2 : ℝ) ^ (2 * ((lvA (m0 d) lvI : ℝ) + 1) -
      ((9 / 10 : ℝ) * (2 * ((lvA (m0 d) lvI : ℝ) + 1)) - ((bb d : ℝ) + 1) / 100)) *
      (2 : ℝ) ^ (-(uh d : ℝ)) ≤ g d
  ge1 : (2 : ℝ) ^ (-(((bb d : ℝ) + 1) / 100)) ≤ g d
  gcd : (2 : ℝ) ^ (-(ST_prime_field_eps βc / 2 *
    (βc * (((2 : ℝ) / 3) ^ (lvI + 1) * m0 d) - 5))) ≤ g d
  gC : (2 : ℝ) ^ (-(β44 * m0 d)) ≤ g d
  gD : ((1 / 2) * d + 13 / 2) * (2 : ℝ) ^ (-((1 / 25 : ℝ) * d - 2)) ≤ g d
  gK : Ktot * g d ≤ (2 : ℝ) ^ (-(γ / 2 * d))
  gs : (12 * 9 ^ ℓC + 7) * g d ≤ 1

lemma ev_good : ∀ᶠ d : ℕ in atTop, Good d := by
  filter_upwards [ev_m44, ev_adv, ev_kC, ev_hL, ev_hLδ, ev_s7, ev_hb, ev_logd_uh, ev_logd_u, ev_u1,
    ev_rh1, ev_cv, ev_hkY, ev_hkx0, ev_g1, ev_g2, ev_gu, ev_gX, ev_ge1, ev_gcd, ev_gC, ev_gD,
    ev_gK Ktot, ev_g_small (12 * 9 ^ ℓC + 7)] with d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24⟩

/-- From this length on, every `d` is good. -/
noncomputable def liD0 : ℕ := Classical.choose (eventually_atTop.1 ev_good)

lemma good_of_le {d : ℕ} (hd : liD0 ≤ d) : Good d :=
  Classical.choose_spec (eventually_atTop.1 ev_good) d hd

/-- The constants of the family. -/
noncomputable def liC : ℝ := max (2 / γ) (2 * KC / β44) + 1
noncomputable def liCv : ℝ := ru / 2

lemma liC_gt : 1 < liC := by
  unfold liC; have := le_max_left (2 / γ) (2 * KC / β44)
  have : 0 < 2 / γ := by have := γ_pos; positivity
  linarith

lemma liCv_pos : 0 < liCv := by unfold liCv; have := ru_pos; positivity

lemma card_t : Fintype.card (Fin tC) = Fintype.card (Bool × ιC) := by
  rw [Fintype.card_prod, card_ιC, Fintype.card_fin, Fintype.card_bool]; rfl

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 16384 in
/-- **[Li23, Lemma 5.1] for `liCB`**, for one good `d`. -/
theorem liCB_strong (Q : LiPrimes) {d : ℕ} (hd : Good d) (a : ℕ) (ha : (a : ℝ) ≤ β44 * m0 d)
    {ε : ℝ} (hε : (2 : ℝ) ^ (-(γ / 2 * d)) ≤ ε) : IsStrongCB (liCBP Q d a) (0.9 * d) ε := by
  have hgD : Dd Q.ip d ≤ g d := (Dd_le Q.ip d).trans hd.gD
  intro PX PY hX hY α α' hne
  rw [isStrongCB_sum_eq_dev]
  have hP := prodW_nonneg PX PY
  have hm := mass_prodW PX PY
  have hI := indep_prodW PX PY
  have hX' := minEnt_prodW_fst PX PY hX
  have hY' := minEnt_prodW_snd PX PY hY
  have hu1 : 1 ≤ uu d := hd.u1
  have hℓ : 1 ≤ ℓC := by unfold ℓC; omega
  have hKuu : Ku * uu d ≤ rh d := by unfold uu; exact Nat.mul_div_le _ _
  have hrhb : rh d ≤ bb d + 1 := by unfold rh; omega
  have hq0 : nqL tC ℓC (uu d) (uu d) 0 ≤ rh d := by
    have hq := nq0_le tC ℓC (uu d) hu1
    have hK3 : 3 * Kq ≤ Ku := by
      unfold Ku
      have : 48 ≤ 48 * ℓC * (1 + tC) := by
        have : 1 ≤ ℓC * (1 + tC) := Nat.one_le_iff_ne_zero.2 (by positivity)
        rw [mul_assoc]; omega
      have := Nat.mul_le_mul_right Kq this
      omega
    calc nqL tC ℓC (uu d) (uu d) 0 ≤ 3 * Kq * uu d := hq
      _ ≤ Ku * uu d := Nat.mul_le_mul_right _ hK3
      _ ≤ rh d := hKuu
  have hkx := hkx0_nat tC ℓC (uu d) hu1 hℓ
  have hny := hny_nat tC ℓC (uu d) hu1
  change _ ≤ 2 + Ku * uu d at hkx
  change _ ≤ Ku * uu d at hny
  have hg0 : 0 ≤ g d := by unfold g; positivity
  have h9 : (0 : ℝ) ≤ 9 ^ ℓC := by positivity
  have hc := chain_bound Q.cond tC ℓC (uu d) (uu d) d (m0 d) lvI (rh d) (uh d) hP
    (A := fun ω => ω.1) (B := fun ω => ω.2) hI Prod.fst Prod.snd Prod.fst Prod.snd
    (fun y => (prefixBits y : AdvCB.Bits (2 * hh d))) (fun x y1 => ipOut Q.ip (hh d) (m0 d) x y1)
    (thm44 Q.cz (m0 d) a hd.m44 ha) hne advE advE_injective (Fintype.equivOfCardEq card_t)
    (D := Dd Q.ip d) (l1 := ((4 * hh d : ℕ) : ℝ)) (s1 := (d : ℝ) / 100) (e3 := (d : ℝ) / 1000)
    (kX0 := 0.9 * d) (kY0 := 0.9 * d)
    (ip_bits_dev Q.ip (hh d) (m0 d) d hP hI Prod.fst Prod.fst Prod.snd (by unfold hh; omega) hX' hY')
    hX' hY'
    (by simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [Real.rpow_natCast]; push_cast; rw [← pow_add]; ring_nf; rfl)
    (Dd_nonneg Q.ip d)
    (by linarith [hgD, hd.g1, hd.gs, mul_nonneg (by positivity : (0 : ℝ) ≤ 12 * 9 ^ ℓC) hg0])
    (by linarith [hd.kC]) (by positivity)
    (δc := βc) (βc := βc) (e1 := ((bb d : ℝ) + 1) / 100) (e2 := (d : ℝ) / 1000)
    (s7 := (d : ℝ) / 100) βc_pos le_rfl (βc_le.trans (by norm_num)) lvI_spec.1 lvI_spec.2
    hd.hL hd.hLδ
    ((Nat.floor_le (by have := βc_pos; positivity)).trans
      (mul_le_mul_of_nonneg_right βc_le_β44 (Nat.cast_nonneg _)))
    hd.s7 hd.hb (by unfold rh uh bb; omega) hd.logd_uh hd.hkY hd.logd_u
    (by
      rcases Nat.eq_zero_or_pos (rh d) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.logb_zero]; positivity
      · refine (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) ?_).trans hd.logd_u
        exact_mod_cast hrhb.trans hd.hb)
    (hq0.trans (hrhb.trans (hd.hb.trans le_rfl)) |>.trans le_rfl |> fun h => by omega)
    hq0
    (by
      have hcast := (Nat.cast_le (α := ℝ)).2 hkx
      have hcast2 : ((Ku * uu d : ℕ) : ℝ) ≤ rh d := by exact_mod_cast hKuu
      push_cast at hcast hcast2
      rw [card_ιC]
      have := hd.hkx0
      simp only [bb] at this
      linarith)
    (by
      have hcast := (Nat.cast_le (α := ℝ)).2 (hny.trans hKuu)
      push_cast at hcast
      linarith)
    (by nlinarith [hd.gX, hd.gu, hd.gs, mul_le_mul_of_nonneg_left hd.gX h9,
      mul_le_mul_of_nonneg_left hd.gu h9])
  refine le_trans hc ?_
  rw [hm, mul_one]
  refine le_trans ?_ (hd.gK.trans hε)
  have hST : (0 : ℝ) ≤ ((lvI : ℝ) + 1) * 2 ^ lvI * (ST_C : ℝ) := by positivity
  have h2I : (0 : ℝ) ≤ 2 ^ (lvI + 1) := by positivity
  unfold Ktot
  nlinarith [hd.g1, hd.g2, hd.gu, hd.gX, hd.ge1, hd.gcd, hd.gC, hgD,
    mul_le_mul_of_nonneg_left hd.gu h9, mul_le_mul_of_nonneg_left hd.gX h9,
    mul_le_mul_of_nonneg_left hd.gcd hST, mul_le_mul_of_nonneg_left hd.ge1 h2I,
    mul_le_mul_of_nonneg_left hd.g2 h2I]

/-- **[Li23, Lemma 5.1]** with the constants `liC`, `liCv`, for the explicit function `liCB`. -/
theorem liCB_spec (Q : LiPrimes) (d : ℕ) (hd : liD0 ≤ d) (a : ℕ) (ε : ℝ) (h0 : 0 < ε)
    (h1 : ε < 1 / 2) (hC : liC * (a + Real.logb 2 (1 / ε)) ≤ d) :
    liCv * d ≤ uu d ∧ IsStrongCB (liCBP Q d a) (0.9 * d) ε := by
  have hg := good_of_le hd
  refine ⟨hg.cv, ?_⟩
  have hC1 := liC_gt
  have hCp : 0 < liC := by linarith
  have hL : 0 < Real.logb 2 (1 / ε) := by
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ h0]; linarith
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hγ := γ_pos
  have hb := β44_pos
  have hK := KC_pos'
  -- the advice is short
  have ha : (a : ℝ) ≤ β44 * m0 d := by
    refine le_trans ?_ hg.adv
    have h1 : liC * a ≤ d := by nlinarith
    have h2 : 2 * KC / β44 ≤ liC := by unfold liC; linarith [le_max_right (2 / γ) (2 * KC / β44)]
    have h3 : (2 * KC / β44) * a ≤ d := le_trans (mul_le_mul_of_nonneg_right h2 ha0) h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hb] at h3
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  -- the error is small
  have he : (2 : ℝ) ^ (-(γ / 2 * d)) ≤ ε := by
    have h1 : liC * Real.logb 2 (1 / ε) ≤ d := by nlinarith
    have h2 : 2 / γ ≤ liC := by unfold liC; linarith [le_max_left (2 / γ) (2 * KC / β44)]
    have h3 : (2 / γ) * Real.logb 2 (1 / ε) ≤ d := le_trans (mul_le_mul_of_nonneg_right h2 hL.le) h1
    have h4 : Real.logb 2 (1 / ε) ≤ γ / 2 * d := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at h3; linarith
    have e : ε = (2 : ℝ) ^ (-Real.logb 2 (1 / ε)) := by
      rw [one_div, Real.logb_inv, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) h0]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact liCB_strong Q hg a ha he

/-- **(L1) as an object, for the explicit construction with the primes `Q`**: the family
`liCBP Q` with its lengths. The constants `liC`, `liCv` and the threshold `liD0` do not depend
on `Q`. -/
noncomputable def liFamP (Q : LiPrimes) : CBFam liC liCv where
  d₀ := liD0
  len d _ _ := uu d
  cb d a _ := liCBP Q d a
  spec d hd a ε h0 h1 hC := liCB_spec Q d hd a ε h0 h1 hC

/-- **(L1) as an object, for the explicit construction**: the family `liCB` (least primes). -/
noncomputable def liFam : CBFam liC liCv := liFamP LiPrimes.least

/-- In particular the Lean predicate `CorrelationBreaker` holds, with the constants `liC`, `liCv`. -/
theorem correlationBreaker_li : CorrelationBreaker liC liCv := liFam.correlationBreaker

end Li51

end Prob
