/-
# Bounds on the parameters of `Family.lean` in terms of `d`
-/
import Pseudorandom.Li51.Family

open Finset Filter Cnmc Cnmc.Explicit AdvCB

namespace Prob

namespace Li51

lemma natDiv_ge (n k : ℕ) (hk : 0 < k) : (n : ℝ) / k - 1 ≤ ((n / k : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod n k
  have h2 := Nat.mod_lt n hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_sub_one hk'.ne', div_le_iff₀ hk']
  have e : (n : ℝ) = k * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have : ((n % k : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h2
  nlinarith

lemma natDiv_le (n k : ℕ) : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le

lemma KC_ge : (1000 : ℝ) ≤ KC := by
  have := N_pos; unfold KC; push_cast
  have : (1 : ℝ) ≤ N := by exact_mod_cast this
  nlinarith

lemma KC_pos' : (0 : ℝ) < KC := by exact_mod_cast KC_pos

/-- The rate of `bb`. -/
noncomputable def rb : ℝ := ((2 : ℝ) / 3) ^ lvI / (3 * KC)

lemma rb_pos : 0 < rb := by unfold rb; have := KC_pos'; positivity

lemma m0_le (d : ℕ) : (m0 d : ℝ) ≤ d / KC := natDiv_le _ _
lemma m0_ge (d : ℕ) : (d : ℝ) / KC - 1 ≤ m0 d := natDiv_ge _ _ KC_pos

lemma pw_le : ((2 : ℝ) / 3) ^ lvI ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma pw_pos : 0 < ((2 : ℝ) / 3) ^ lvI := by positivity

lemma bb_le (d : ℕ) : (bb d : ℝ) ≤ m0 d + 4 := by
  have := lvA_le (m0 d) lvI
  have h0 : (0 : ℝ) ≤ m0 d := Nat.cast_nonneg _
  unfold bb
  have : ((2 : ℝ) / 3) ^ lvI * ((m0 d : ℝ) / 3) ≤ m0 d := by
    have := pw_le; nlinarith
  linarith

lemma bb_ge (d : ℕ) : rb * d - 1 ≤ bb d := by
  have h := lvA_ge (m0 d) lvI
  have hm := m0_ge d
  have := pw_le; have := pw_pos; have := KC_pos'
  unfold bb
  have e : rb * d = ((2 : ℝ) / 3) ^ lvI * ((d / KC) / 3) := by unfold rb; field_simp
  rw [e]
  nlinarith

lemma rh_le (d : ℕ) : (rh d : ℝ) ≤ (bb d + 1) / 8 := by
  have := natDiv_le (bb d + 1) 8; unfold rh; push_cast at this ⊢; exact this
lemma rh_ge (d : ℕ) : ((bb d : ℝ) + 1) / 8 - 1 ≤ rh d := by
  have := natDiv_ge (bb d + 1) 8 (by norm_num); unfold rh; push_cast at this ⊢; exact this
lemma uh_le (d : ℕ) : (uh d : ℝ) ≤ (bb d + 1) / 4 := by
  have := natDiv_le (bb d + 1) 4; unfold uh; push_cast at this ⊢; exact this
lemma uh_ge (d : ℕ) : ((bb d : ℝ) + 1) / 4 - 1 ≤ uh d := by
  have := natDiv_ge (bb d + 1) 4 (by norm_num); unfold uh; push_cast at this ⊢; exact this
lemma uu_le (d : ℕ) : (uu d : ℝ) ≤ rh d := by
  have := natDiv_le (rh d) Ku
  have hK : (1 : ℝ) ≤ Ku := by exact_mod_cast Ku_pos
  have h0 : (0 : ℝ) ≤ rh d := Nat.cast_nonneg _
  unfold uu
  exact this.trans (div_le_self h0 hK)
lemma uu_ge (d : ℕ) : (rh d : ℝ) / Ku - 1 ≤ uu d := natDiv_ge _ _ Ku_pos
lemma hh_le (d : ℕ) : (hh d : ℝ) ≤ 3 * d / 20 := by
  have := natDiv_le (3 * d) 20; unfold hh; push_cast at this ⊢; exact this
lemma hh_ge (d : ℕ) : 3 * (d : ℝ) / 20 - 1 ≤ hh d := by
  have := natDiv_ge (3 * d) 20 (by norm_num); unfold hh; push_cast at this ⊢; exact this

/-! ### The inner-product error -/

/-- The error of the inner product step (`ip_bits_dev` with `k = 0.9d`). -/
noncomputable def Dd (Pc : PrimeChoice) (d : ℕ) : ℝ :=
  (1 / 2) * (((ipMod (m0 d) : ℕ) : ℝ) * (6 * Real.log (ipPrime Pc (hh d) : ℕ) + 6) *
    (ipPrime Pc (hh d) : ℕ) *
      (2 : ℝ) ^ (-((0.9 * (d : ℝ) - (d - 2 * hh d) + (0.9 * (d : ℝ) - (d - 2 * hh d))) / 2)) +
    ((ipMod (m0 d) : ℕ) : ℝ) / (ipPrime Pc (hh d) : ℕ))

lemma Dd_nonneg (Pc : PrimeChoice) (d : ℕ) : 0 ≤ Dd Pc d := by
  unfold Dd
  have hn : (1 : ℝ) ≤ (ipPrime Pc (hh d) : ℕ) := by exact_mod_cast (ipPrime Pc (hh d)).pos
  have := Real.log_nonneg hn
  positivity

lemma Dd_le (Pc : PrimeChoice) (d : ℕ) : Dd Pc d ≤ ((1 / 2) * d + 13 / 2) * (2 : ℝ) ^ (-((1 / 25 : ℝ) * d - 2)) := by
  set h := hh d
  set n : ℝ := ((ipPrime Pc h : ℕ) : ℝ) with hn
  have hn1 : (2 : ℝ) ^ (h : ℝ) < n := by
    rw [Real.rpow_natCast, hn]; exact_mod_cast Pc.gt h
  have hn2 : n ≤ (2 : ℝ) ^ ((h : ℝ) + 1) := by
    rw [show (h : ℝ) + 1 = ((h + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, hn]
    exact_mod_cast Pc.le h
  have hnpos : 0 < n := lt_trans (by positivity) hn1
  have hM : ((ipMod (m0 d) : ℕ) : ℝ) = (2 : ℝ) ^ ((10 * m0 d : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; simp [ipMod]
  have hlog : Real.log n ≤ h + 1 := by
    have := Real.log_le_log hnpos hn2
    rw [Real.log_rpow (by norm_num)] at this
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have : (0 : ℝ) ≤ h + 1 := by positivity
    nlinarith
  have hhle := hh_le d
  have hhge := hh_ge d
  have hm := m0_le d
  have hK := KC_ge
  have hKp := KC_pos'
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm10 : ((10 * m0 d : ℕ) : ℝ) ≤ d / 100 := by
    push_cast
    have : (d : ℝ) / KC ≤ d / 1000 := div_le_div_of_nonneg_left hd0 (by norm_num) hK
    linarith
  -- the first term
  have t1 : ((ipMod (m0 d) : ℕ) : ℝ) * n *
      (2 : ℝ) ^ (-((0.9 * (d : ℝ) - (d - 2 * h) + (0.9 * (d : ℝ) - (d - 2 * h))) / 2)) ≤
      (2 : ℝ) ^ (-((1 / 25 : ℝ) * d - 2)) := by
    rw [hM]
    calc (2 : ℝ) ^ ((10 * m0 d : ℕ) : ℝ) * n *
          (2 : ℝ) ^ (-((0.9 * (d : ℝ) - (d - 2 * h) + (0.9 * (d : ℝ) - (d - 2 * h))) / 2))
        ≤ (2 : ℝ) ^ ((10 * m0 d : ℕ) : ℝ) * (2 : ℝ) ^ ((h : ℝ) + 1) *
          (2 : ℝ) ^ (-((0.9 * (d : ℝ) - (d - 2 * h) + (0.9 * (d : ℝ) - (d - 2 * h))) / 2)) := by
          gcongr
      _ = (2 : ℝ) ^ (((10 * m0 d : ℕ) : ℝ) + ((h : ℝ) + 1) -
            ((0.9 * (d : ℝ) - (d - 2 * h) + (0.9 * (d : ℝ) - (d - 2 * h))) / 2)) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1
      _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          linarith
  have t2 : ((ipMod (m0 d) : ℕ) : ℝ) / n ≤ (2 : ℝ) ^ (-((1 / 25 : ℝ) * d - 2)) := by
    rw [hM, div_le_iff₀ hnpos]
    calc (2 : ℝ) ^ ((10 * m0 d : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-((1 / 25) * d - 2) + (h : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num); linarith
      _ = (2 : ℝ) ^ (-((1 / 25 : ℝ) * d - 2)) * (2 : ℝ) ^ (h : ℝ) := Real.rpow_add two_pos _ _
      _ ≤ _ := by gcongr
  have hl6 : 6 * Real.log n + 6 ≤ d + 12 := by linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (h : ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
    linarith)
  have hE : 0 ≤ (2 : ℝ) ^ (-((1 / 25 : ℝ) * d - 2)) := by positivity
  have hX : 0 ≤ ((ipMod (m0 d) : ℕ) : ℝ) * n *
      (2 : ℝ) ^ (-((0.9 * (d : ℝ) - (d - 2 * h) + (0.9 * (d : ℝ) - (d - 2 * h))) / 2)) := by
    positivity
  unfold Dd
  rw [← hn]
  have : ((ipMod (m0 d) : ℕ) : ℝ) * (6 * Real.log n + 6) * n *
      (2 : ℝ) ^ (-((0.9 * (d : ℝ) - (d - 2 * h) + (0.9 * (d : ℝ) - (d - 2 * h))) / 2)) =
      (6 * Real.log n + 6) * (((ipMod (m0 d) : ℕ) : ℝ) * n *
      (2 : ℝ) ^ (-((0.9 * (d : ℝ) - (d - 2 * h) + (0.9 * (d : ℝ) - (d - 2 * h))) / 2))) := by ring
  rw [this]
  have := mul_le_mul hl6 t1 hX (by linarith)
  nlinarith

end Li51

end Prob
