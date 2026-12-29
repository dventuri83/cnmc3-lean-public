/-
# (L1♭) proved: the family `cb17Fam : CB17Fam C17 cv17`

The parameters of `cb17` from `(d, a, ε)`: `U = 8⌈log₂(da/ε)⌉ + 64`, `ℓ = ⌈log₂ a⌉`,
`J = ⌊log₄(⌊d/400⌋/(5000 U))⌋`. Under `C17 · log₂ a · log₂(da/ε) ≤ d` with `C17 = 1.32·10¹³`
the hypotheses of `cb17_dev` hold and its error is at most `ε`; the output has
`aL U (J + 1) ≥ d/10⁵` bits.
-/
import Pseudorandom.Li17.Spec
import CnmcLean.Explicit.PrimeFree.Cited17

open Finset Cnmc Cnmc.Explicit

namespace Prob

namespace L17

/-- `log₂(da/ε)`. -/
noncomputable def Lg (d a : ℕ) (ε : ℝ) : ℝ := Real.logb 2 (d * a / ε)
noncomputable def pU (d a : ℕ) (ε : ℝ) : ℕ := 8 * ⌈Lg d a ε⌉₊ + 64
def pl (a : ℕ) : ℕ := Nat.clog 2 a
noncomputable def pJ (d a : ℕ) (ε : ℝ) : ℕ := Nat.log 4 (gm d / (5000 * pU d a ε))

/-- The constants of (L1♭) for `cb17`. -/
def C17 : ℝ := 13200000000000
noncomputable def cv17 : ℝ := 1 / 100000

section Bounds

variable {a : ℕ}

lemma pl_bounds (ha : 2 ≤ a) : a ≤ 2 ^ pl a ∧ (pl a : ℝ) + 1 ≤ 3 * Real.logb 2 a ∧
    1 ≤ Real.logb 2 a ∧ (pl a + 1) * 9 ^ pl a ≤ 32 * a ^ 5 := by
  have h1 : a ≤ 2 ^ pl a := Nat.le_pow_clog (by norm_num) a
  have h2 : 2 ^ (pl a).pred < a := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpos : 0 < pl a := Nat.clog_pos (by norm_num) (by omega)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hlog1 : 1 ≤ Real.logb 2 a := by
    rw [show (1 : ℝ) = Real.logb 2 2 by simp]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast ha)
  have h3 : ((pl a).pred : ℝ) < Real.logb 2 a := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) ha0, Real.rpow_natCast]; exact_mod_cast h2
  have h4 : ((pl a).pred : ℝ) = pl a - 1 := by
    rw [Nat.pred_eq_sub_one, Nat.cast_sub (by omega)]; simp
  refine ⟨h1, by linarith, hlog1, ?_⟩
  -- `ℓ + 1 ≤ 2^ℓ < 2a` and `9^ℓ ≤ 16^ℓ = (2^ℓ)^4 < (2a)^4`
  have h5 : 2 ^ pl a < 2 * a := by
    have : 2 ^ pl a = 2 * 2 ^ (pl a).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
    omega
  have h6 : pl a + 1 ≤ 2 ^ pl a := Nat.lt_two_pow_self
  have h7 : 9 ^ pl a ≤ (2 ^ pl a) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  calc (pl a + 1) * 9 ^ pl a ≤ (2 * a) * (2 * a) ^ 4 :=
        Nat.mul_le_mul (by omega) (h7.trans (Nat.pow_le_pow_left h5.le 4))
    _ = 32 * a ^ 5 := by ring

end Bounds

section Params

variable {d a : ℕ} {ε : ℝ}

lemma Lg_bounds (hd : 1 ≤ d) (ha : 2 ≤ a) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    2 ≤ Lg d a ε ∧ Real.logb 2 d ≤ Lg d a ε ∧ 8 * Lg d a ε + 64 ≤ pU d a ε ∧
      (pU d a ε : ℝ) ≤ 44 * Lg d a ε ∧ 64 ≤ pU d a ε := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hD : (4 : ℝ) < d * a / ε := by
    rw [lt_div_iff₀ hε0]; nlinarith
  have hDd : (d : ℝ) ≤ d * a / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hL2 : 2 ≤ Lg d a ε := by
    unfold Lg
    have := (Real.lt_logb_iff_rpow_lt (b := 2) (x := 2) (by norm_num) (by linarith)).2
      (by rw [Real.rpow_two]; norm_num; linarith)
    linarith
  have hLd : Real.logb 2 d ≤ Lg d a ε :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hDd
  have hc1 : Lg d a ε ≤ ⌈Lg d a ε⌉₊ := Nat.le_ceil _
  have hc2 : (⌈Lg d a ε⌉₊ : ℝ) < Lg d a ε + 1 := Nat.ceil_lt_add_one (by linarith)
  have hU : (pU d a ε : ℝ) = 8 * ⌈Lg d a ε⌉₊ + 64 := by unfold pU; push_cast; ring
  refine ⟨hL2, hLd, by rw [hU]; linarith, by rw [hU]; linarith, by unfold pU; omega⟩

lemma eta_le (hd : 1 ≤ d) (ha : 2 ≤ a) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    eta (pU d a ε) ≤ (2 : ℝ) ^ (-(64 : ℝ)) * (ε / (d * a ^ 5)) := by
  obtain ⟨-, -, hU, -, -⟩ := Lg_bounds hd ha hε0 hε1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  set D := (d : ℝ) * a / ε with hDdef
  have hD0 : 0 < D := by positivity
  have hDd : (d : ℝ) ≤ D := by rw [hDdef, le_div_iff₀ hε0]; nlinarith
  have hDa : (a : ℝ) ≤ D := by rw [hDdef, le_div_iff₀ hε0]; nlinarith
  have hDe : 1 / ε ≤ D := by
    rw [hDdef, div_le_div_iff_of_pos_right hε0]; nlinarith
  have hD1 : 1 ≤ D := by linarith
  have h1 : eta (pU d a ε) ≤ (2 : ℝ) ^ (-(64 : ℝ)) * (2 : ℝ) ^ (Lg d a ε * (-8)) := by
    unfold eta
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (Lg d a ε * (-8)) = (D ^ 8)⁻¹ := by
    rw [Real.rpow_mul (by norm_num), Lg, Real.rpow_logb (by norm_num) (by norm_num) hD0,
      Real.rpow_neg hD0.le, show ((8 : ℝ)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : (d : ℝ) * a ^ 5 / ε ≤ D ^ 8 := by
    have e1 : (d : ℝ) * a ^ 5 / ε = d * a ^ 5 * (1 / ε) := by ring
    have e2 : D ^ 8 = D * D ^ 5 * D * D := by ring
    rw [e1, e2]
    have h5 : (a : ℝ) ^ 5 ≤ D ^ 5 := pow_le_pow_left₀ (by linarith) hDa 5
    have hp : 0 ≤ (a : ℝ) ^ 5 := by positivity
    calc (d : ℝ) * a ^ 5 * (1 / ε) ≤ D * D ^ 5 * D :=
          mul_le_mul (mul_le_mul hDd h5 hp (by linarith)) hDe (by positivity) (by positivity)
      _ ≤ D * D ^ 5 * D * D := le_mul_of_one_le_right (by positivity) hD1
  have h4 : (D ^ 8)⁻¹ ≤ ε / (d * a ^ 5) := by
    rw [show ε / ((d : ℝ) * a ^ 5) = ((d : ℝ) * a ^ 5 / ε)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) h3
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))

lemma two_pow_neg64 : (2 : ℝ) ^ (-(64 : ℝ)) * 10000000 ≤ 1 := by
  rw [Real.rpow_neg (by norm_num), show ((64 : ℝ)) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

end Params

section Fam

variable {d a : ℕ} {ε : ℝ}

/-- The conditions of `cb17_dev` from those of (L1♭). -/
lemma params_ok (hd : 1 ≤ d) (ha : 2 ≤ a) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hC : C17 * Real.logb 2 a * Real.logb 2 (d * a / ε) ≤ d) :
    100000000000 * ((pl a + 1) * pU d a ε) ≤ d ∧ 1 ≤ gm d / (5000 * pU d a ε) := by
  obtain ⟨hL2, -, -, hU44, hU64⟩ := Lg_bounds hd ha hε0 hε1
  obtain ⟨-, hl3, hlog1, -⟩ := pl_bounds ha
  have hr : 100000000000 * (((pl a : ℝ) + 1) * pU d a ε) ≤ d := by
    have h1 : ((pl a : ℝ) + 1) * pU d a ε ≤ (3 * Real.logb 2 a) * (44 * Lg d a ε) :=
      mul_le_mul hl3 hU44 (Nat.cast_nonneg _) (by linarith)
    unfold C17 at hC; unfold Lg at h1
    nlinarith
  have hn : 100000000000 * ((pl a + 1) * pU d a ε) ≤ d := by exact_mod_cast hr
  refine ⟨hn, ?_⟩
  have hP : pU d a ε ≤ (pl a + 1) * pU d a ε := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.one_le_div_iff (by omega)]
  unfold gm
  omega

lemma len_ok (hd : 1 ≤ d) (ha : 2 ≤ a) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hC : C17 * Real.logb 2 a * Real.logb 2 (d * a / ε) ≤ d) :
    cv17 * d ≤ aL (pU d a ε) (pJ d a ε + 1) := by
  obtain ⟨hn, hN⟩ := params_ok hd ha hε0 hε1 hC
  have hU64 := (Lg_bounds hd ha hε0 hε1).2.2.2.2
  set U := pU d a ε
  set N := gm d / (5000 * U) with hNdef
  have h1 : N < 4 ^ (pJ d a ε + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 : gm d < 5000 * U * (N + 1) := by
    rw [hNdef]; exact Nat.lt_mul_div_succ _ (by omega)
  have h3 : gm d < 5000 * (U * 4 ^ (pJ d a ε + 1)) := by
    calc gm d < 5000 * U * (N + 1) := h2
      _ ≤ 5000 * U * 4 ^ (pJ d a ε + 1) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have h4 : aL U (pJ d a ε + 1) = 330 * (U * 4 ^ (pJ d a ε + 1)) + 12 * U := by unfold aL hA; ring
  have h5 : d ≤ 100000 * aL U (pJ d a ε + 1) := by
    have hg1 : 1 ≤ gm d := by
      have := Nat.div_pos_iff.1 (by omega : 0 < N); unfold gm at *; omega
    unfold gm at h3 hg1; rw [h4]; omega
  have h6 : (d : ℝ) ≤ 100000 * (aL U (pJ d a ε + 1) : ℝ) := by exact_mod_cast h5
  unfold cv17; linarith

/-- The error of `cb17` is at most `ε`, and the smallness condition of `cb17_dev` holds. -/
lemma err_ok (hd : 1 ≤ d) (ha : 2 ≤ a) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    eta (pU d a ε) * (100000 * ((pl a : ℝ) + 1) * 9 ^ pl a) ≤ 1 ∧
    eta (pU d a ε) * (458 * (pJ d a ε : ℝ) + 2000 + 15104 * ((pl a : ℝ) + 1) * 9 ^ pl a) ≤ ε := by
  have hη := eta_le hd ha hε0 hε1
  have hη0 := eta_pos (pU d a ε)
  have h64 := two_pow_neg64
  have h64p : (0 : ℝ) < (2 : ℝ) ^ (-(64 : ℝ)) := by positivity
  obtain ⟨-, -, -, h32⟩ := pl_bounds ha
  have h32r : ((pl a : ℝ) + 1) * 9 ^ pl a ≤ 32 * (a : ℝ) ^ 5 := by exact_mod_cast h32
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have ha5 : (1 : ℝ) ≤ (a : ℝ) ^ 5 := one_le_pow₀ ha1
  have hJd : (pJ d a ε : ℝ) ≤ d := by
    have : pJ d a ε ≤ d := (Nat.log_le_self 4 _).trans ((Nat.div_le_self _ _).trans
      (by unfold gm; exact Nat.div_le_self _ _))
    exact_mod_cast this
  have hda : (0 : ℝ) < d * a ^ 5 := by positivity
  -- `η · d a⁵ ≤ 2^{-64} ε`
  have hk : eta (pU d a ε) * (d * a ^ 5) ≤ (2 : ℝ) ^ (-(64 : ℝ)) * ε := by
    calc eta (pU d a ε) * (d * a ^ 5) ≤ (2 : ℝ) ^ (-(64 : ℝ)) * (ε / (d * a ^ 5)) * (d * a ^ 5) :=
          mul_le_mul_of_nonneg_right hη hda.le
      _ = (2 : ℝ) ^ (-(64 : ℝ)) * ε := by field_simp
  have hdad : (d : ℝ) ≤ d * a ^ 5 := le_mul_of_one_le_right (by linarith) ha5
  have hada : (a : ℝ) ^ 5 ≤ d * a ^ 5 := le_mul_of_one_le_left (by linarith) hd1
  constructor
  · calc eta (pU d a ε) * (100000 * ((pl a : ℝ) + 1) * 9 ^ pl a)
        = 100000 * (eta (pU d a ε) * (((pl a : ℝ) + 1) * 9 ^ pl a)) := by ring
      _ ≤ 100000 * (eta (pU d a ε) * (32 * (d * a ^ 5))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hη0.le) (by norm_num)
      _ = 3200000 * (eta (pU d a ε) * (d * a ^ 5)) := by ring
      _ ≤ 3200000 * ((2 : ℝ) ^ (-(64 : ℝ)) * ε) := by gcongr
      _ ≤ 1 := by nlinarith
  · calc eta (pU d a ε) * (458 * (pJ d a ε : ℝ) + 2000 + 15104 * ((pl a : ℝ) + 1) * 9 ^ pl a)
        ≤ eta (pU d a ε) * (1000000 * (d * a ^ 5)) := by
          gcongr
          have : 15104 * ((pl a : ℝ) + 1) * 9 ^ pl a = 15104 * (((pl a : ℝ) + 1) * 9 ^ pl a) := by
            ring
          rw [this]; nlinarith
      _ = 1000000 * (eta (pU d a ε) * (d * a ^ 5)) := by ring
      _ ≤ 1000000 * ((2 : ℝ) ^ (-(64 : ℝ)) * ε) := by gcongr
      _ ≤ ε := by nlinarith

/-- **(L1♭) proved**: the explicit family `cb17` has the properties of [Li17, Lemma 5.3]. -/
noncomputable def cb17Fam : CB17Fam C17 cv17 where
  d₀ := 1
  len d a ε := aL (pU d a ε) (pJ d a ε + 1)
  cb d a ε := fun x y α => cb17 (pU d a ε) (pl a) d (pJ d a ε) x y α
  spec := by
    intro d hd a ε ha hε0 hε1 hC
    refine ⟨len_ok hd ha hε0 hε1 hC, ?_⟩
    intro PX PY hX hY α α' hα
    refine le_of_eq_of_le (isStrongCB_sum_eq_dev
      (fun x y α => cb17 (pU d a ε) (pl a) d (pJ d a ε) x y α) PX PY α α') ?_
    obtain ⟨hn, hN⟩ := params_ok hd ha hε0 hε1 hC
    obtain ⟨-, hLd, -, -, hU64⟩ := Lg_bounds hd ha hε0 hε1
    obtain ⟨hpow, -, -, -⟩ := pl_bounds ha
    obtain ⟨he1, he2⟩ := err_ok hd ha hε0 hε1
    have hlogU : Real.logb 2 d ≤ pU d a ε := by
      obtain ⟨-, -, h8, -, -⟩ := Lg_bounds hd ha hε0 hε1
      have hL2 := (Lg_bounds hd ha hε0 hε1).1
      linarith
    have hJ : 5000 * ((pU d a ε : ℝ) * 4 ^ pJ d a ε) ≤ gm d := by
      have h1 : 4 ^ pJ d a ε ≤ gm d / (5000 * pU d a ε) := Nat.pow_log_le_self 4 (by omega)
      have h2 : 5000 * (pU d a ε * 4 ^ pJ d a ε) ≤ gm d := by
        calc 5000 * (pU d a ε * 4 ^ pJ d a ε) = (5000 * pU d a ε) * 4 ^ pJ d a ε := by ring
          _ ≤ (5000 * pU d a ε) * (gm d / (5000 * pU d a ε)) := Nat.mul_le_mul_left _ h1
          _ ≤ gm d := Nat.mul_div_le _ _
      exact_mod_cast h2
    exact (cb17_dev hU64 hlogU hn hJ he1 PX PY hX hY α α' hα hpow).trans he2

end Fam

end L17

end Prob
