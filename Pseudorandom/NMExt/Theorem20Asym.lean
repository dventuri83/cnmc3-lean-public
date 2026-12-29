/-
# Theorem 11.2.20 in the asymptotic form of the thesis

`theorem_11_2_20_core` has explicit parameters `T, Λ, l, N₀, σ`. Here they are chosen as powers of
`p` (with an exponent that depends only on the polynomial bound `PolyBd.spBound`), which shows that
the hypotheses can all be met for every large prime `p`: there is `δ > 0` such that, for sources of
rate `1 - δ`, the error is at most `M · p^{-δ}`.
-/
import Pseudorandom.NMExt.Theorem20

open Finset

namespace NMExt

open SumProduct4

/-- For `c > 0`, `x^c ≥ K` for all large `x`. -/
lemma eventually_rpow_ge (c K : ℝ) (hc : 0 < c) :
    ∀ x : ℝ, (max K 1) ^ (1 / c) ≤ x → K ≤ x ^ c := by
  intro x hx
  have h1 : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  have h0 : (0 : ℝ) ≤ (max K 1) ^ (1 / c) := by positivity
  calc K ≤ max K 1 := le_max_left _ _
    _ = ((max K 1) ^ (1 / c)) ^ c := by
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hc.ne', Real.rpow_one]
    _ ≤ x ^ c := Real.rpow_le_rpow h0 hx hc.le

lemma rpow_mono' {x u v : ℝ} (hx : 1 ≤ x) (h : u ≤ v) : x ^ u ≤ x ^ v :=
  Real.rpow_le_rpow_of_exponent_le hx h

/-- The arithmetic of the error in `theorem_11_2_20`. -/
lemma asym_error (x : ℝ) (hx1 : 1 ≤ x) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1 / 12320) (M : ℝ)
    (hM : 0 ≤ M) (T : ℕ) (hTle : (T : ℝ) ≤ x ^ a) (hTlt : x ^ a < T + 1) (s : ℝ)
    (hS9 : x ^ (2 - 2 * (a / 16)) ≤ s) (c6 : 302 * (96 / a + 6) ≤ x ^ (a / 16)) :
    (1 / 2 : ℝ) * (M * (6 * Real.log x + 6) *
        (x / Real.sqrt s * (1 / (x ^ a) ^ 6 + 1 / Real.sqrt (T + 1)) +
          (30 * T * (x ^ (a / 4)) ^ 2 / x + 12 / x ^ (a / 4) + 1 / x ^ a) +
          x / x ^ (a / 4) / x ^ (1 - a / 16) + 256 / x ^ (1 - a / 16)) + M / x) ≤
      M * x ^ (-(a / 16)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hpow : ∀ u v : ℝ, x ^ u * x ^ v = x ^ (u + v) := fun u v => (Real.rpow_add hx0 u v).symm
  have hinv : ∀ u : ℝ, 1 / x ^ u = x ^ (-u) := fun u => by rw [Real.rpow_neg hx0.le, one_div]
  have hnat : ∀ (u : ℝ) (k : ℕ), (x ^ u) ^ k = x ^ (u * k) := fun u k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  have hmono : ∀ u v : ℝ, u ≤ v → x ^ u ≤ x ^ v := fun u v h => rpow_mono' hx1 h
  set δ := a / 16 with hδ
  have hS9pos : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hS9
  -- the error terms
  set e := x ^ (-(3 * a / 16)) with he_def
  have he0 : 0 < e := by positivity
  have hc : x / Real.sqrt s ≤ x ^ δ := by
    have h1 : x ^ (1 - δ) ≤ Real.sqrt s := by
      rw [Real.le_sqrt (by positivity) hS9pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      push_cast; convert hS9 using 2; ring
    rw [div_le_iff₀ (Real.sqrt_pos.2 hS9pos)]
    calc x = x ^ δ * x ^ (1 - δ) := by rw [hpow]; simp
      _ ≤ x ^ δ * Real.sqrt s := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hxδ0 : 0 ≤ x ^ δ := by positivity
  have t1 : x / Real.sqrt s * (1 / (x ^ a) ^ 6 + 1 / Real.sqrt (T + 1)) ≤ 2 * e := by
    have h1 : 1 / (x ^ a) ^ 6 = x ^ (-(6 * a)) := by rw [hnat, hinv]; ring_nf
    have h2 : 1 / Real.sqrt (T + 1) ≤ x ^ (-(a / 2)) := by
      have : x ^ (a / 2) ≤ Real.sqrt (T + 1) := by
        rw [Real.le_sqrt (by positivity) (by positivity), hnat]; ring_nf; push_cast; linarith
      rw [← hinv]; exact one_div_le_one_div_of_le (by positivity) this
    calc x / Real.sqrt s * (1 / (x ^ a) ^ 6 + 1 / Real.sqrt (T + 1))
        ≤ x ^ δ * (x ^ (-(6 * a)) + x ^ (-(a / 2))) := by
          rw [h1]; exact mul_le_mul hc (by linarith) (by positivity) hxδ0
      _ = x ^ (δ + -(6 * a)) + x ^ (δ + -(a / 2)) := by rw [mul_add, hpow, hpow]
      _ ≤ e + e := add_le_add (hmono _ _ (by simp only [δ]; linarith))
          (hmono _ _ (by simp only [δ]; linarith))
      _ = 2 * e := by ring
  have t2 : 30 * T * (x ^ (a / 4)) ^ 2 / x + 12 / (x ^ (a / 4)) + 1 / (x ^ a) ≤ 43 * e := by
    have h1 : 30 * (T : ℝ) * (x ^ (a / 4)) ^ 2 / x ≤ 30 * e := by
      have hΛ2 : (x ^ (a / 4)) ^ 2 = x ^ (a / 2) := by rw [hnat]; ring_nf
      rw [hΛ2, div_le_iff₀ hx0]
      calc 30 * (T : ℝ) * x ^ (a / 2) ≤ 30 * x ^ a * x ^ (a / 2) := by gcongr
        _ = 30 * x ^ (a + a / 2) := by rw [mul_assoc, hpow]
        _ ≤ 30 * x ^ (-(3 * a / 16) + 1) :=
          mul_le_mul_of_nonneg_left (hmono _ _ (by linarith)) (by norm_num)
        _ = 30 * e * x := by rw [← hpow, Real.rpow_one]; ring
    have h2 : 12 / (x ^ (a / 4)) ≤ 12 * e := by
      rw [div_eq_mul_one_div, hinv]
      exact mul_le_mul_of_nonneg_left (hmono _ _ (by linarith)) (by norm_num)
    have h3 : 1 / (x ^ a) ≤ e := by rw [hinv]; exact hmono _ _ (by linarith)
    linarith
  have t3 : x / (x ^ (a / 4)) / (x ^ (1 - δ)) ≤ e := by
    have : x / (x ^ (a / 4)) / (x ^ (1 - δ)) = x ^ (1 + -(a / 4) + -(1 - δ)) := by
      rw [← hpow, ← hpow, Real.rpow_one, ← hinv, ← hinv]; ring
    rw [this]; exact le_of_eq (by congr 1; simp only [δ]; ring)
  have t4 : 256 / (x ^ (1 - δ)) ≤ 256 * e := by
    rw [div_eq_mul_one_div, hinv]
    exact mul_le_mul_of_nonneg_left (hmono _ _ (by simp only [δ]; linarith)) (by norm_num)
  have hε : x / Real.sqrt s * (1 / (x ^ a) ^ 6 + 1 / Real.sqrt (T + 1)) +
      (30 * T * (x ^ (a / 4)) ^ 2 / x + 12 / (x ^ (a / 4)) + 1 / (x ^ a)) + x / (x ^ (a / 4)) / (x ^ (1 - δ)) + 256 / (x ^ (1 - δ)) ≤ 302 * e := by
    linarith
  have hlog : 6 * Real.log x + 6 ≤ (96 / a + 6) * x ^ (a / 16) := by
    have h1 : Real.log x ≤ x ^ (a / 16) / (a / 16) := Real.log_le_rpow_div hx0.le (by positivity)
    have h2 : 1 ≤ x ^ (a / 16) := Real.one_le_rpow hx1 (by positivity)
    have h3 : x ^ (a / 16) / (a / 16) = 16 / a * x ^ (a / 16) := by field_simp
    rw [h3] at h1
    have h4 : (96 / a + 6) * x ^ (a / 16) = 6 * (16 / a * x ^ (a / 16)) + 6 * x ^ (a / 16) := by
      ring
    rw [h4]; linarith
  have hM : (0 : ℝ) ≤ M := by positivity
  have hfin1 : M * (6 * Real.log x + 6) * (302 * e) ≤ M * x ^ (-δ) := by
    have h1 : (6 * Real.log x + 6) * (302 * e) ≤ x ^ (-δ) := by
      calc (6 * Real.log x + 6) * (302 * e) ≤ (96 / a + 6) * x ^ (a / 16) * (302 * e) :=
            mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = 302 * (96 / a + 6) * (x ^ (a / 16) * e) := by ring
        _ ≤ x ^ (a / 16) * (x ^ (a / 16) * e) := mul_le_mul_of_nonneg_right c6 (by positivity)
        _ = x ^ (-δ) := by rw [he_def, hpow, hpow]; congr 1; simp only [δ]; ring
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hM
  have hfin2 : M / x ≤ M * x ^ (-δ) := by
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ hM
    have : 1 / x = x ^ (-(1 : ℝ)) := by rw [← hinv, Real.rpow_one]
    rw [this]; exact hmono _ _ (by simp only [δ]; linarith)
  have hlog0 : 0 ≤ 6 * Real.log x + 6 := by
    have := Real.log_nonneg hx1; linarith
  calc (1 / 2 : ℝ) * (M * (6 * Real.log x + 6) *
        (x / Real.sqrt s * (1 / (x ^ a) ^ 6 + 1 / Real.sqrt (T + 1)) +
          (30 * T * (x ^ (a / 4)) ^ 2 / x + 12 / (x ^ (a / 4)) + 1 / (x ^ a)) + x / (x ^ (a / 4)) / (x ^ (1 - δ)) + 256 / (x ^ (1 - δ))) + M / x)
      ≤ (1 / 2 : ℝ) * (M * (6 * Real.log x + 6) * (302 * e) + M / x) := by
        gcongr
    _ ≤ (1 / 2 : ℝ) * (M * x ^ (-δ) + M * x ^ (-δ)) := by gcongr
    _ = M * x ^ (-δ) := by ring

set_option maxRecDepth 20000 in
set_option linter.constructorNameAsVariable false in
/-- **Theorem 11.2.20** (thesis form, for flat sources): there is `δ > 0` such that for every large
prime `p`, all sets `S i ⊆ F_p` of size at least `p^{1-δ}`, every `S9 ⊆ F_p²` of size at least
`p^{2-2δ}`, all tampering functions with `f₁` free of fixed points on `S 0` and every output size
`M`, `SD((nmExt(X, Y), nmExt(f(X), f₉(Y))) ; (U_M, nmExt(f(X), f₉(Y)))) ≤ M · p^{-δ}`. -/
theorem theorem_11_2_20 : ∃ δ : ℝ, 0 < δ ∧ ∃ p₀ : ℕ, ∀ (n M : ℕ+) [Fact (n : ℕ).Prime],
    p₀ ≤ (n : ℕ) → ∀ (S : Fin 8 → Finset (ZMod n)) (S9 : Finset (ZMod n × ZMod n))
      (f : Fin 8 → ZMod n → ZMod n) (f9 : ZMod n × ZMod n → ZMod n × ZMod n),
      (∀ x ∈ S 0, f 0 x ≠ x) → (∀ i, (n : ℝ) ^ (1 - δ) ≤ #(S i)) →
      (n : ℝ) ^ (2 - 2 * δ) ≤ #S9 →
      (1 / 2 : ℝ) * ∑ z : ZMod M, ∑ z' : ZMod M,
        |(∑ x ∈ Fintype.piFinset S, ∑ y ∈ S9,
            if nmExt n M x y = z ∧ nmExt n M (fun i => f i (x i)) (f9 y) = z' then
              1 / ((#(Fintype.piFinset S) : ℝ) * #S9) else 0) -
          1 / (M : ℝ) * ∑ x ∈ Fintype.piFinset S, ∑ y ∈ S9,
            if nmExt n M (fun i => f i (x i)) (f9 y) = z' then
              1 / ((#(Fintype.piFinset S) : ℝ) * #S9) else 0| ≤
        M * (n : ℝ) ^ (-δ) := by
  obtain ⟨C, D, hC, hCD⟩ := PolyBd.spBound
  set a : ℝ := 1 / (12320 * ((D : ℝ) + 1)) with ha_def
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 / 12320 := by
    rw [ha_def]; gcongr; nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have haD : a * D ≤ 1 / 12320 := by
    rw [ha_def, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  set δ := a / 16
  refine ⟨δ, by positivity, ?_⟩
  -- the thresholds
  set K₁ := (max (2 ^ 47) 1 : ℝ) ^ (1 / a)
  set K₂ := (max 2 1 : ℝ) ^ (1 / (a / 4))
  set K₃ := (max 20 1 : ℝ) ^ (1 / (1 - 7 * a / 4))
  set K₄ := (max 52 1 : ℝ) ^ (1 / (1 / 2 - 1542 * a))
  set K₅ := (max (C + 1) 1 : ℝ) ^ (1 / (1 - 1357 * a * D))
  set K₆ := (max (302 * (96 / a + 6)) 1 : ℝ) ^ (1 / (a / 16))
  refine ⟨⌈max (max (max K₁ K₂) (max K₃ K₄)) (max K₅ K₆)⌉₊ + 16, ?_⟩
  intro n M _ hn S S9 f f9 hfix hS hS9
  set x : ℝ := (n : ℝ) with hx_def
  have hx16 : (16 : ℝ) ≤ x := by
    have : (16 : ℕ) ≤ (n : ℕ) := le_trans (Nat.le_add_left _ _) hn
    exact le_trans (by norm_num) (Nat.cast_le.2 this : ((16 : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ))
  have hxK : max (max (max K₁ K₂) (max K₃ K₄)) (max K₅ K₆) ≤ x := by
    have : (⌈max (max (max K₁ K₂) (max K₃ K₄)) (max K₅ K₆)⌉₊ : ℝ) ≤ x := by
      have h' : ⌈max (max (max K₁ K₂) (max K₃ K₄)) (max K₅ K₆)⌉₊ ≤ (n : ℕ) :=
        le_trans (Nat.le_add_right _ _) hn
      exact (Nat.cast_le.2 h' : _ ≤ ((n : ℕ) : ℝ))
    exact (Nat.le_ceil _).trans this
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have c1 : (2 : ℝ) ^ 47 ≤ x ^ a := eventually_rpow_ge a _ ha x (by
    refine le_trans ?_ hxK; simp only [K₁]; exact le_max_of_le_left (le_max_of_le_left
      (le_max_left _ _)))
  have c2 : (2 : ℝ) ≤ x ^ (a / 4) := eventually_rpow_ge (a / 4) _ (by positivity) x (by
    refine le_trans ?_ hxK; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  have c3 : (20 : ℝ) ≤ x ^ (1 - 7 * a / 4) := eventually_rpow_ge _ _ (by linarith) x (by
    refine le_trans ?_ hxK; exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
  have c4 : (52 : ℝ) ≤ x ^ (1 / 2 - 1542 * a) := eventually_rpow_ge _ _ (by linarith) x (by
    refine le_trans ?_ hxK; exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
  have c5 : C + 1 ≤ x ^ (1 - 1357 * a * D) := eventually_rpow_ge _ _ (by nlinarith) x (by
    refine le_trans ?_ hxK; exact le_max_of_le_right (le_max_left _ _))
  have c6 : 302 * (96 / a + 6) ≤ x ^ (a / 16) := eventually_rpow_ge _ _ (by positivity) x (by
    refine le_trans ?_ hxK; exact le_max_of_le_right (le_max_right _ _))
  -- rpow bookkeeping
  have hpow : ∀ u v : ℝ, x ^ u * x ^ v = x ^ (u + v) := fun u v => (Real.rpow_add hx0 u v).symm
  have hinv : ∀ u : ℝ, 1 / x ^ u = x ^ (-u) := fun u => by rw [Real.rpow_neg hx0.le, one_div]
  have hnat : ∀ (u : ℝ) (k : ℕ), (x ^ u) ^ k = x ^ (u * k) := fun u k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  have hmono : ∀ u v : ℝ, u ≤ v → x ^ u ≤ x ^ v := fun u v h => rpow_mono' hx1 h
  have hx1pow : ∀ u : ℝ, x * x ^ u = x ^ (1 + u) := fun u => by
    rw [Real.rpow_add hx0, Real.rpow_one]
  -- the parameters
  set l : ℝ := x ^ a with hl_def
  set Λ : ℝ := x ^ (a / 4) with hΛ_def
  set T : ℕ := ⌊x ^ a⌋₊ with hT_def
  set N₀ : ℕ := Nat.sqrt n + 4 with hN₀_def
  set σ : ℝ := x ^ (1 - δ) with hσ_def
  have hxa1 : 1 ≤ x ^ a := Real.one_le_rpow hx1 ha.le
  have hT1 : 1 ≤ T := Nat.le_floor (by simpa using hxa1)
  have hTle : (T : ℝ) ≤ x ^ a := Nat.floor_le (by positivity)
  have hTlt : x ^ a < T + 1 := Nat.lt_floor_add_one _
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow hx1 (by positivity)
  have hl0 : 0 < l := by positivity
  have hΛ3 : Λ ^ 3 = x ^ (3 * a / 4) := by rw [hnat]; ring_nf
  have hlΛ : 2 * Λ ^ 3 ≤ l := by
    have e2 : l = x ^ (a / 4) * x ^ (3 * a / 4) := by
      rw [hpow]; show x ^ a = _; congr 1; ring
    rw [hΛ3, e2]; exact mul_le_mul_of_nonneg_right c2 (by positivity)
  have hP2 : P2 n = x ^ (2 : ℝ) := by
    simp only [P2, x]; rw [← Real.rpow_natCast]; norm_num
  have hunit : 20 * (n : ℝ) * T * Λ ^ 3 ≤ P2 n := by
    rw [hP2, hΛ3]
    calc 20 * x * (T : ℝ) * x ^ (3 * a / 4) ≤ 20 * x * x ^ a * x ^ (3 * a / 4) := by
          gcongr
      _ = 20 * x ^ (1 + 7 * a / 4) := by
          rw [mul_assoc (20 * x), hpow, mul_assoc, hx1pow]; ring_nf
      _ ≤ x ^ (1 - 7 * a / 4) * x ^ (1 + 7 * a / 4) :=
          mul_le_mul_of_nonneg_right c3 (by positivity)
      _ = x ^ (2 : ℝ) := by rw [hpow]; ring_nf
  have hN₀ : 4 ≤ N₀ := Nat.le_add_left _ _
  have hN₀p : (n : ℕ) ≤ N₀ ^ 2 := by
    have := Nat.lt_succ_sqrt' (n : ℕ)
    simp only [N₀]; nlinarith
  have hsqrt : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hN₀x : (N₀ : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hx0.le]
      have h := (Nat.cast_le (α := ℝ)).2 (Nat.sqrt_le' (n : ℕ))
      push_cast at h; exact h
    have h2 : (4 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
    simp only [N₀]; push_cast; rw [← hsqrt]; linarith
  have hsize : 2 * l ^ 1357 * (4 * T ^ 2 * (n * N₀) + n * (T + 17) : ℕ) ≤ P2 n / l ^ 183 := by
    have hl183 : 0 < l ^ 183 := by positivity
    rw [le_div_iff₀ hl183, hP2]
    push_cast
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have hTa2 : (T : ℝ) ^ 2 ≤ x ^ (2 * a) := by
      calc (T : ℝ) ^ 2 ≤ (x ^ a) ^ 2 := pow_le_pow_left₀ hT0 hTle 2
        _ = x ^ (2 * a) := by rw [hnat]; ring_nf
    have hb1 : 4 * (T : ℝ) ^ 2 * (x * N₀) ≤ 8 * x ^ (3 / 2 + 2 * a) := by
      calc 4 * (T : ℝ) ^ 2 * (x * N₀) ≤ 4 * x ^ (2 * a) * (x * (2 * x ^ (1 / 2 : ℝ))) := by
            gcongr
        _ = 8 * (x ^ (2 * a) * (x * x ^ (1 / 2 : ℝ))) := by ring
        _ = 8 * x ^ (3 / 2 + 2 * a) := by rw [hx1pow, hpow]; ring_nf
    have hb2 : x * ((T : ℝ) + 17) ≤ 18 * x ^ (3 / 2 + 2 * a) := by
      have h1 : (T : ℝ) + 17 ≤ 18 * x ^ a := by linarith
      have h2 : x ^ (1 + a) ≤ x ^ (3 / 2 + 2 * a) := hmono _ _ (by linarith)
      calc x * ((T : ℝ) + 17) ≤ x * (18 * x ^ a) := mul_le_mul_of_nonneg_left h1 hx0.le
        _ = 18 * x ^ (1 + a) := by rw [← hx1pow]; ring
        _ ≤ 18 * x ^ (3 / 2 + 2 * a) := by linarith
    have hl1357 : l ^ 1357 = x ^ (1357 * a) := by rw [hnat]; ring_nf
    have hl183' : l ^ 183 = x ^ (183 * a) := by rw [hnat]; ring_nf
    rw [hl1357, hl183']
    calc 2 * x ^ (1357 * a) * (4 * (T : ℝ) ^ 2 * (x * N₀) + x * ((T : ℝ) + 17)) * x ^ (183 * a)
        ≤ 2 * x ^ (1357 * a) * (26 * x ^ (3 / 2 + 2 * a)) * x ^ (183 * a) := by
          gcongr; linarith
      _ = 52 * x ^ (3 / 2 + 1542 * a) := by
          rw [show 2 * x ^ (1357 * a) * (26 * x ^ (3 / 2 + 2 * a)) * x ^ (183 * a) =
            52 * (x ^ (1357 * a) * x ^ (3 / 2 + 2 * a) * x ^ (183 * a)) by ring, hpow, hpow]
          ring_nf
      _ ≤ x ^ (1 / 2 - 1542 * a) * x ^ (3 / 2 + 1542 * a) :=
          mul_le_mul_of_nonneg_right c4 (by positivity)
      _ = x ^ (2 : ℝ) := by rw [hpow]; ring_nf
  have hbig : spBound (l ^ 1357) * P2 n < (n : ℝ) ^ 3 := by
    have hL : 1 ≤ l ^ 1357 := one_le_pow₀ (by linarith)
    obtain ⟨_, hsp⟩ := hCD _ hL
    have hlD : (l ^ 1357) ^ D = x ^ (1357 * a * D) := by
      rw [← pow_mul, hnat]; push_cast; ring_nf
    have hpos : 0 < x ^ (1357 * a * D) := by positivity
    have hx3 : (n : ℝ) ^ 3 = x ^ (1 - 1357 * a * D) * x ^ (1357 * a * D) * x ^ (2 : ℝ) := by
      rw [hpow, hpow]; simp only [x]; rw [← Real.rpow_natCast]; norm_num
    rw [hP2, hx3]
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    calc spBound (l ^ 1357) ≤ C * x ^ (1357 * a * D) := by rw [← hlD]; exact hsp
      _ < (C + 1) * x ^ (1357 * a * D) := by nlinarith
      _ ≤ x ^ (1 - 1357 * a * D) * x ^ (1357 * a * D) := mul_le_mul_of_nonneg_right c5 hpos.le
  -- the sizes
  have hσ0 : 0 < σ := by positivity
  have hS9pos : (0 : ℝ) < #S9 := lt_of_lt_of_le (by positivity) hS9
  have hS9ne : S9.Nonempty := card_pos.1 (by exact_mod_cast hS9pos)
  have hp5 : 5 ≤ (n : ℕ) := le_trans (by norm_num) (le_trans (Nat.le_add_left _ _) hn)
  have core := theorem_11_2_20_core n M hp5 S S9 hS9ne f f9 hfix T hT1 Λ l hΛ1 c1 hlΛ hunit N₀
    hN₀ hN₀p hsize hbig σ hσ0 hS
  refine core.trans ?_
  exact asym_error x hx1 a ha ha1 (M : ℝ) (by positivity) T hTle hTlt (#S9 : ℝ) hS9 c6

end NMExt
