/-
# The extractor without primes (Definition C.29 and Theorem C.30 (i), (ii))

This file is the copy of `sharp_family` (`ExtParams.lean`) for the lengths of Definition C.29:
`αn` becomes `E = ⌊σn/⌈log₂ n⌉⌋`, the deficiency `δ_Li n` becomes `D = ⌊E/3⌋`, `ε_H = ε_cb = 2^{-E}`,
and the correlation breaker is (L1♭) = [Li17, Lemma 5.3] (`CB17Fam`). The security of the modified
extractor (`extT_nm`) and the pre-image counts (`extT_count`) are used unchanged.
-/
import CnmcLean.Explicit.PrimeFree.Params

open Finset Filter

namespace Cnmc

namespace Explicit

lemma flN1_split (C : ℝ) (n : ℕ) : n = flN1 C n + (n - flN1 C n) := by
  have := flE_le_n C n; unfold flN1; omega

/-- The input layout: the first `n₁ = E` bits give `x₁ ∈ L` (through `eL`), the other bits give
`(x₃, x₄, x₀, x₅)` (through `eR`). -/
noncomputable def flatInput {L K : Type} (C : ℝ) (n : ℕ) (eL : Bits (flN1 C n) ≃ L)
    (eR : Bits (n - flN1 C n) ≃ Bits (shN3 n) × Bits (shN4 n) × K × Bits (flN5 C n)) :
    Bits n ≃ Inp L (Bits (shN3 n)) (Bits (shN4 n)) K (Bits (flN5 C n)) :=
  (splitBits (flN1 C n) (n - flN1 C n) (flN1_split C n)).trans (Equiv.prodCongr eL eR)

/-- **The extractor `Ext♭` of Definition C.29 on `{0,1}^n`, with output length `l`**, as a formula
in the objects `F1` (L1♭) and `F2` (L2) and in the encodings `π, ι₂, eA, eL, eR`; the same formula as
`sharpExt`, with `AdvCB = F1.cb n₃ a 2^{-E}`. -/
noncomputable def flatExt {C cv αie Cie : ℝ} (F1 : CB17Fam C cv) (F2 : IEFam αie Cie) (n : ℕ)
    {L K : Type} [Field L] [Fintype L] [DecidableEq L] [Field K] [Fintype K] [DecidableEq K]
    (π : L →+ K) (ι2 : Bits (shN3 n) × Bits (shN4 n) × Bits (flN5 C n) → Fin (flDm C n) → K)
    (eA : L × L × K × K ≃ Bits (flA C n)) (eL : Bits (flN1 C n) ≃ L)
    (eR : Bits (n - flN1 C n) ≃ Bits (shN3 n) × Bits (shN4 n) × K × Bits (flN5 C n)) (l : ℕ) :
    Bits n → Bits n → Bits l :=
  fun x y => extT π ι2 eA (F1.cb (shN3 n) (flA C n) (flEcb C n))
    (truncE (F2.ext (shN4 n) (shEie cv αie Cie n)) l) prefixBits (flatInput C n eL eR x)
    (flatInput C n eL eR y)

/-- The map `Φ` of Definition C.29, in the same encodings. -/
noncomputable def flatPhi (C : ℝ) (n : ℕ)
    {L K : Type} [Field L] [Field K]
    (π : L →+ K) (ι2 : Bits (shN3 n) × Bits (shN4 n) × Bits (flN5 C n) → Fin (flDm C n) → K)
    (eL : Bits (flN1 C n) ≃ L)
    (eR : Bits (n - flN1 C n) ≃ Bits (shN3 n) × Bits (shN4 n) × K × Bits (flN5 C n))
    (x y : Bits n) : (L × K × Bits (shN3 n)) × (L × K × Bits (shN3 n)) :=
  PhiT π ι2 (flatInput C n eL eR x) (flatInput C n eL eR y)

/-- The sum of the errors in Step 5 of Theorem C.30 is at most `2^{-E/25}`. -/
lemma error_arith_flat {n e r Dm D cie s B εc εe εH cK : ℝ} (hE : 1800 ≤ e)
    (hr : e / 4 - 1 ≤ r) (hr' : r ≤ e / 4) (hD : D ≤ e / 3) (hDm0 : 0 ≤ Dm) (hDm : Dm ≤ n + 1)
    (h2n : 2 * (n + 1) ≤ (2 : ℝ) ^ (e / 8)) (hcie : e ≤ cie * n)
    (hs : s = 2 ^ (n - e) * 2 ^ (-(n - D))) (hB : B = 2 ^ ((r + e) / 2) * s)
    (hεc : εc = 2 ^ (-e)) (hεe : εe = 2 ^ (-(cie * n))) (hεH : εH = 2 ^ (-e)) (hcK : cK = 2 ^ r) :
    1 / 2 * (2 * (Dm / cK + B + 4 * εH + εc + εe)) ≤ (2 : ℝ) ^ (-(e / 25)) := by
  subst hs hB hεc hεe hεH hcK
  have t1 : Dm / 2 ^ r ≤ 2 ^ (-(e / 24)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    have h1 : (2 : ℝ) ^ (-r) ≤ 2 * 2 ^ (-(e / 4)) := by
      rw [two_mul_rpow]; apply two_rpow_le; linarith
    calc Dm * 2 ^ (-r) ≤ (n + 1) * (2 * 2 ^ (-(e / 4))) :=
          mul_le_mul hDm h1 (by positivity) (by linarith)
      _ = 2 * (n + 1) * 2 ^ (-(e / 4)) := by ring
      _ ≤ 2 ^ (e / 8) * 2 ^ (-(e / 4)) := mul_le_mul_of_nonneg_right h2n (by positivity)
      _ = 2 ^ (e / 8 + -(e / 4)) := rpow_mul_rpow _ _
      _ ≤ _ := two_rpow_le (by linarith)
  have t2 : (2 : ℝ) ^ ((r + e) / 2) * (2 ^ (n - e) * 2 ^ (-(n - D))) ≤ 2 ^ (-(e / 24)) := by
    rw [rpow_mul_rpow, rpow_mul_rpow]; apply two_rpow_le; linarith
  have t3 : (2 : ℝ) ^ (-e) ≤ 2 ^ (-(e / 24)) := two_rpow_le (by linarith)
  have t4 : (2 : ℝ) ^ (-(cie * n)) ≤ 2 ^ (-(e / 24)) := two_rpow_le (by linarith)
  have h8 : 1 / 2 * (2 * (Dm / 2 ^ r + 2 ^ ((r + e) / 2) * (2 ^ (n - e) * 2 ^ (-(n - D))) +
      4 * 2 ^ (-e) + 2 ^ (-e) + 2 ^ (-(cie * n)))) ≤ 8 * 2 ^ (-(e / 24)) := by linarith
  refine h8.trans ?_
  have e8 : (8 : ℝ) * 2 ^ (-(e / 24)) = 2 ^ (3 + -(e / 24)) := by
    rw [← rpow_mul_rpow]; norm_num
  rw [e8]; exact two_rpow_le (by linarith)

set_option maxHeartbeats 4000000 in
/-- **Theorem C.30** (i), (ii), without the running times, for **every** choice of the fields
`L ≅ 𝔽_{2^E}`, `K ≅ 𝔽_{2^r}`, of the additive surjection `π`, of the injection `ι₂` and of the
bijections `eA, eL, eR`: `Ext♭` is an `(n - D, 2^{-E/25})`-non-malleable extractor, with the exact
pre-image counts. -/
theorem flat_family {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) (d0 n0' : ℕ) :
    ∃ N0 : ℕ, ∀ (F1 : CB17Fam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' →
    ∀ n : ℕ, N0 ≤ n → shCout cv αie Cie * n ≤ shLmax (cv := cv) F2 n ∧
    ∀ l : ℕ, l ≤ shLmax (cv := cv) F2 n →
    ∀ (L K : Type) [Field L] [Fintype L] [DecidableEq L] [Field K] [Fintype K] [DecidableEq K],
    Fintype.card L = 2 ^ flN1 C n → Fintype.card K = 2 ^ flR C n →
    ∀ π : L →+ K, Function.Surjective π →
    ∀ ι2 : Bits (shN3 n) × Bits (shN4 n) × Bits (flN5 C n) → Fin (flDm C n) → K,
    Function.Injective ι2 →
    ∀ (eA : L × L × K × K ≃ Bits (flA C n)) (eL : Bits (flN1 C n) ≃ L)
      (eR : Bits (n - flN1 C n) ≃ Bits (shN3 n) × Bits (shN4 n) × K × Bits (flN5 C n)),
    IsNMExt (flatExt F1 F2 n π ι2 eA eL eR l) ((n : ℝ) - flD C n)
        ((2 : ℝ) ^ (-((flE C n : ℝ) / 25))) ∧
      ∀ (φ : (L × K × Bits (shN3 n)) × (L × K × Bits (shN3 n))) (w : Bits l),
        (univ.filter fun p : Bits n × Bits n => flatPhi C n π ι2 eL eR p.1 p.2 = φ ∧
        flatExt F1 F2 n π ι2 eA eL eR l p.1 p.2 = w).card * 2 ^ l =
          2 ^ (2 * shN4 n + 2 * flN5 C n) := by
  classical
  set ρ : ℝ := shρ with hρdef
  have hρ : ρ = 1 / 200 := rfl
  have hρ0 : 0 < ρ := by rw [hρ]; norm_num
  have hC0 : 0 < C := by linarith
  set σ : ℝ := flσ C with hσdef
  have hσ0 : 0 < σ := flσ_pos hC0
  have hσC : C * σ = ρ / 4 := by rw [hσdef, flσ_eq hC.le]; field_simp; try rfl
  set μ : ℝ := shμ cv with hμdef
  have hμd : μ = min cv (1 / 6) := rfl
  have hμ0 : 0 < μ := by rw [hμd]; exact lt_min hcv (by norm_num)
  have hμcv : μ ≤ cv := by rw [hμd]; exact min_le_left _ _
  have hμ6 : μ ≤ 1 / 6 := by rw [hμd]; exact min_le_right _ _
  set cie : ℝ := shCie cv αie Cie with hciedef
  have hcied : cie = min (15 * αie * ρ) (μ * ρ / (2 * Cie)) := rfl
  have hcie0 : 0 < cie := by rw [hcied]; exact lt_min (by positivity) (by positivity)
  have hcie1 : cie ≤ 15 * αie * ρ := by rw [hcied]; exact min_le_left _ _
  have hcie2 : cie ≤ μ * ρ / (2 * Cie) := by rw [hcied]; exact min_le_right _ _
  have hδ0 : 0 < min cie (ρ / 80) := lt_min hcie0 (by positivity)
  have hev := (ev_flE_ge hC0 2400).and ((ev_lin ((d0 : ℝ) + 1) ρ hρ0).and
    ((ev_lin ((n0' : ℝ) + 1) ρ hρ0).and ((ev_log Cie (μ * ρ / 4) hCie (by positivity)).and
    ((ev_lin 64 cie hcie0).and ((ev_flE_le hC0 hδ0).and ((ev_flL_sq (4 * C / ρ)).and
    ((ev_flL_sq (25 / σ)).and ((ev_lin (32 * 51) ρ hρ0).and (eventually_ge_atTop 2)))))))))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  refine ⟨N0, fun F1 F2 hdF hnF n hn => ?_⟩
  obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8, hρn, A10⟩ := hN0 n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnpos : (0 : ℝ) < n := by
    rcases hn0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hρn; norm_num at hρn
  -- `E` and `L`
  set E := flE C n with hEd
  set e : ℝ := (E : ℝ) with hed
  set Lg := flL n with hLgd
  have hL1 : (1 : ℝ) ≤ Lg := by exact_mod_cast one_le_flL n A10
  have heL : e * Lg ≤ σ * n := flE_upper hC0 n A10
  have heδ : e ≤ cie * n ∧ e ≤ ρ / 80 * n := by
    have h1 : min cie (ρ / 80) * n ≤ cie * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn0
    have h2 : min cie (ρ / 80) * n ≤ ρ / 80 * n :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hn0
    exact ⟨A6.trans h1, A6.trans h2⟩
  obtain ⟨heC, heρ⟩ := heδ
  -- the block lengths
  set n1 := flN1 C n with hn1d
  set r := flR C n with hrd
  set D := flD C n with hDd
  set n3 := shN3 n with hn3d
  set n4 := shN4 n with hn4d'
  have hn4d : n4 = 30 * n3 := rfl
  have hn1E : n1 = E := rfl
  have hrE : r = E / 4 := rfl
  have hDE : D = E / 3 := rfl
  have fn1 : (n1 : ℝ) = e := rfl
  have fr : (r : ℝ) ≤ e / 4 := by
    rw [hed, hrE]; exact Nat.cast_div_le
  have fr' : e / 4 - 1 ≤ r := by
    have h : E < 4 * (r + 1) := by omega
    have h' : (E : ℝ) < 4 * ((r : ℝ) + 1) := by exact_mod_cast h
    rw [hed]; linarith
  have fD : (D : ℝ) ≤ e / 3 := by
    rw [hed, hDE]; exact Nat.cast_div_le
  have fn3 : (n3 : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
  have fn3' : ρ * n - 1 ≤ n3 := by
    have h : ρ * n < (n3 : ℝ) + 1 := Nat.lt_floor_add_one (ρ * n); linarith
  have hsum : n1 + n3 + n4 + r ≤ n := by
    have : ((n1 + n3 + n4 + r : ℕ) : ℝ) ≤ n := by
      push_cast [hn4d]
      rw [hρ] at fn3 heρ
      linarith
    exact_mod_cast this
  set n5 := flN5 C n with hn5d'
  have hn5d : n5 = n - (n1 + n3 + n4 + r) := rfl
  have hn_eq : n1 + n3 + n4 + r + n5 = n := by omega
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hrn1 : r ≤ n1 := by rw [hrE, hn1E]; omega
  have hn1ne : n1 ≠ 0 := by omega
  have hrne : r ≠ 0 := by omega
  set Dm := flDm C n with hDmd'
  have hDmd : Dm = (n3 + n4 + n5) / r + 1 := rfl
  have hDm : n3 + n4 + n5 ≤ r * Dm := (Nat.lt_mul_div_succ _ (by omega)).le
  have hDm' : Dm ≤ n + 1 := by
    have := Nat.div_le_self (n3 + n4 + n5) r; omega
  -- the fields
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set a := flA C n with had'
  have had : a = 2 * n1 + 2 * r := rfl
  have ha2 : 2 ≤ a := by omega
  have har : (a : ℝ) ≤ 5 / 2 * e := by
    have : (a : ℝ) = 2 * n1 + 2 * r := by rw [had]; push_cast; ring
    rw [this, fn1]; linarith
  -- the correlation breaker (L1♭)
  set εcb : ℝ := flEcb C n with hεcbd'
  have hεcbd : εcb = (2 : ℝ) ^ (-e) := rfl
  have hεcb0 : 0 < εcb := by rw [hεcbd]; positivity
  have hεcb1 : εcb < 1 / 2 := by
    rw [hεcbd, show (1 : ℝ) / 2 = 2 ^ (-1 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hcbcond : C * Real.logb 2 a * Real.logb 2 (n3 * a / εcb) ≤ n3 := by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hn30 : (0 : ℝ) < n3 := by linarith
    have hlogn : Real.logb 2 n ≤ Lg := logb_le_flL n (by omega)
    have han : (a : ℝ) ≤ n := by rw [hρ] at heρ; linarith
    have hla : Real.logb 2 a ≤ Lg :=
      (Real.logb_le_logb_of_le (by norm_num) ha0 han).trans hlogn
    have hla0 : 0 ≤ Real.logb 2 a :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ a))
    have hl3 : Real.logb 2 n3 ≤ Lg :=
      (Real.logb_le_logb_of_le (by norm_num) hn30 (by rw [hρ] at fn3; linarith)).trans hlogn
    have hl30 : 0 ≤ Real.logb 2 n3 := Real.logb_nonneg (by norm_num) (by linarith)
    have hl : Real.logb 2 (n3 * a / εcb) = Real.logb 2 n3 + Real.logb 2 a + e := by
      rw [Real.logb_div (by positivity) hεcb0.ne', Real.logb_mul hn30.ne' ha0.ne', hεcbd,
        Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    rw [hl]
    have h1 : Real.logb 2 a * (Real.logb 2 n3 + Real.logb 2 a + e) ≤ Lg * (2 * Lg + e) :=
      mul_le_mul hla (by linarith) (by linarith) (by linarith)
    have h2 : C * (Lg * (2 * Lg + e)) = 2 * C * Lg ^ 2 + C * (e * Lg) := by ring
    have h3 : C * (e * Lg) ≤ C * (σ * n) := mul_le_mul_of_nonneg_left heL hC0.le
    have h4 : C * (σ * n) = ρ / 4 * n := by rw [← mul_assoc, hσC]
    have h5 : 4 * C / ρ * (Lg : ℝ) ^ 2 ≤ n := A7
    have h6 : 2 * C * (Lg : ℝ) ^ 2 ≤ ρ / 2 * n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hρ0] at h5; nlinarith
    calc C * Real.logb 2 a * (Real.logb 2 n3 + Real.logb 2 a + e)
        = C * (Real.logb 2 a * (Real.logb 2 n3 + Real.logb 2 a + e)) := by ring
      _ ≤ C * (Lg * (2 * Lg + e)) := mul_le_mul_of_nonneg_left h1 hC0.le
      _ ≤ n3 := by rw [h2]; linarith
  have hd0 : d0 ≤ n3 := by
    have : (d0 : ℝ) ≤ n3 := by linarith
    exact_mod_cast this
  obtain ⟨hm, hcb⟩ := F1.spec n3 (hdF.trans hd0) a εcb ha2 hεcb0 hεcb1 hcbcond
  set m := F1.len n3 a εcb with hmdef
  set cb := F1.cb n3 a εcb with hcbdef
  -- `2(n+1) ≤ 2^{E/8}`
  have h2n : 2 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (e / 8) := by
    have hp : n ≤ 2 ^ Lg := Nat.le_pow_clog (by norm_num) n
    have hp' : (n : ℝ) ≤ 2 ^ (Lg : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hp
    have h1 : 2 * ((n : ℝ) + 1) ≤ 2 ^ ((Lg : ℝ) + 2) := by
      rw [← rpow_mul_rpow, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    refine h1.trans (two_rpow_le ?_)
    have h5 : 25 / σ * (Lg : ℝ) ^ 2 ≤ n := A8
    have h6 : 25 * (Lg : ℝ) ^ 2 ≤ σ * n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hσ0] at h5; linarith
    have h7 : 25 * (Lg : ℝ) ≤ σ * n / Lg := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h8 := flE_lower C n
    rw [← hσdef, ← hLgd, ← hEd] at h8
    linarith
  -- the seeded extractor
  set εie : ℝ := shEie cv αie Cie n with hεied'
  have hεied : εie = (2 : ℝ) ^ (-(cie * n)) := rfl
  have hεie0 : 0 < εie := by rw [hεied]; positivity
  have hn0' : n0' ≤ n4 := by
    have : (n0' : ℝ) ≤ n3 := by linarith
    have : n0' ≤ n3 := by exact_mod_cast this
    omega
  have hn4r : (n4 : ℝ) = 30 * n3 := by push_cast [hn4d]; ring
  have hεie1 : (2 : ℝ) ^ (-(αie * n4)) < εie := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    rw [hn4r]
    have e1 : cie * n ≤ 15 * αie * ρ * n := mul_le_mul_of_nonneg_right hcie1 hn0
    have e2 : αie * (ρ * n - 1) ≤ αie * n3 := mul_le_mul_of_nonneg_left fn3' hai0.le
    have e3 : 0 < αie * (ρ * n - 2) := mul_pos hai0 (by linarith)
    linarith
  have hεie2 : εie < 1 := by
    have : 0 < cie * n := mul_pos hcie0 hnpos
    rw [hεied]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨hdd, hℓ1, hEe, hEf⟩ := F2.spec n4 (hnF.trans hn0') εie hεie1 hεie2
  set dd := F2.seed n4 εie with hdddef
  set E := F2.ext n4 εie with hEdef
  -- the seed length
  have hn4pos : (0 : ℝ) < n4 := by rw [hn4r]; linarith
  have hn4n : (n4 : ℝ) ≤ n := by
    have : n4 ≤ n := by omega
    exact_mod_cast this
  have hddup : (dd : ℝ) ≤ 3 / 4 * (μ * ρ * n) := by
    have hl : Real.logb 2 (n4 / εie) = Real.logb 2 n4 + cie * n := by
      rw [Real.logb_div hn4pos.ne' hεie0.ne', hεied, Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    have hl2 : Real.logb 2 n4 ≤ Real.logb 2 n := Real.logb_le_logb_of_le (by norm_num) hn4pos hn4n
    have hc : Cie * cie ≤ μ * ρ / 2 := by
      have := mul_le_mul_of_nonneg_left hcie2 hCie.le
      rwa [show Cie * (μ * ρ / (2 * Cie)) = μ * ρ / 2 by field_simp] at this
    rw [hl] at hdd
    have e1 : Cie * Real.logb 2 n4 ≤ Cie * Real.logb 2 n := mul_le_mul_of_nonneg_left hl2 hCie.le
    have e2 : Cie * cie * n ≤ μ * ρ / 2 * n := mul_le_mul_of_nonneg_right hc hn0
    have e3 : Cie * (Real.logb 2 n4 + cie * n) = Cie * Real.logb 2 n4 + Cie * cie * n := by ring
    linarith
  have hdm : dd ≤ m := by
    have e1 : μ * (n3 : ℝ) ≤ cv * n3 := mul_le_mul_of_nonneg_right hμcv (Nat.cast_nonneg _)
    have e2 : μ * (ρ * n - 1) ≤ μ * n3 := mul_le_mul_of_nonneg_left fn3' hμ0.le
    have e3 : 0 ≤ μ * (ρ * n / 4 - 1) := mul_nonneg hμ0.le (by linarith)
    have : (dd : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hℓr : ((3 * dd / 10 : ℕ) : ℝ) * 10 ≤ 3 * dd := by
    have : (3 * dd / 10) * 10 ≤ 3 * dd := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hℓr' : 3 * (dd : ℝ) ≤ ((3 * dd / 10 : ℕ) : ℝ) * 10 + 9 := by
    have : 3 * dd ≤ (3 * dd / 10) * 10 + 9 := by omega
    exact_mod_cast this
  have hℓup : ((3 * dd / 10 : ℕ) : ℝ) ≤ ρ * n / 20 := by
    have e1 : μ * (ρ * n) ≤ 1 / 6 * (ρ * n) := mul_le_mul_of_nonneg_right hμ6 (by linarith)
    linarith
  obtain ⟨f, hf⟩ := bit_balanced hℓ1
  have hlb := seed_lb hEe f hf (by
    rw [card_bits, show (2 : ℝ) ^ (0.9 * (n4 : ℝ)) * 2 = 2 ^ (0.9 * (n4 : ℝ) + 1) by
      rw [← rpow_mul_rpow, Real.rpow_one]]
    push_cast
    rw [← Real.rpow_natCast]
    apply two_rpow_le
    rw [hn4r]; linarith)
  have hddlow : cie * n - 1 ≤ dd := by
    rw [card_bits] at hlb
    have : (1 : ℝ) / (2 * ((2 ^ dd : ℕ) : ℝ)) = 2 ^ (-(dd : ℝ) - 1) := by
      push_cast
      rw [show -(dd : ℝ) - 1 = -((dd : ℝ) + 1) by ring, Real.rpow_neg (by norm_num),
        Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one, one_div, mul_comm]
    rw [this, hεied, Real.rpow_le_rpow_left_iff (by norm_num)] at hlb
    linarith
  have hLm : shLmax (cv := cv) F2 n = 3 * dd / 10 := rfl
  refine ⟨?_, ?_⟩
  · rw [hLm]; change cie / 4 * n ≤ _; linarith
  intro l hlℓ L K _ _ _ _ _ _ hcardL hcardK π hπ ι2 hι2 eA eL eR
  rw [hLm] at hlℓ
  replace hcardL : Fintype.card L = 2 ^ n1 := hcardL
  replace hcardK : Fintype.card K = 2 ^ r := hcardK
  have hcardA : Fintype.card (L × L × K ×
      K) = 2 ^ a := by
    simp only [Fintype.card_prod, hcardL, hcardK, had]; ring
  have hℓup' : (l : ℝ) ≤ ρ * n / 20 := le_trans (by exact_mod_cast hlℓ) hℓup
  -- the prefix
  have hmd : m = dd + (m - dd) := by omega
  let pre : Bits m → Bits dd := fun v => (splitBits dd (m - dd) hmd v).1
  have hpre : ∀ r', (univ.filter fun v => pre v = r').card * Fintype.card (Bits dd) =
      Fintype.card (Bits m) := fun r' => by
    rw [card_bits, card_bits]; exact card_trunc_fiber hmd r'
  -- the input
  have hnn1 : n = n1 + (n - n1) := flN1_split C n
  let eI := flatInput C n eL eR
  have he : eI = (splitBits n1 (n - n1) hnn1).trans (Equiv.prodCongr eL eR) := rfl
  -- `IExt_l`
  set El := truncE E l with hEld
  have hElf : ∀ r' o, (univ.filter fun b => El b r' = o).card * Fintype.card (Bits l) =
      Fintype.card (Bits n4) := fun r' o => by
    rw [card_bits l]
    exact truncE_fiber hlℓ (fun r o => by rw [card_bits]; exact hEf r o) r' o
  have hEle : IsSeededExt El (0.9 * n4) εie :=
    hEe.comp_trunc (fun o => (prefixBits o : Bits l)) (fun o' => by
      rw [card_bits, card_bits]; exact card_prefix_fiber hlℓ o') (by rw [card_bits]; positivity)
  have hpre_eq : (fun v => (prefixBits v : Bits dd)) = pre := funext fun v => prefixBits_eq hmd v
  have hExt : flatExt F1 F2 n π ι2 eA eL eR l =
      fun x y => extT π ι2 eA cb El pre (eI x) (eI y) := by
    rw [← hpre_eq]; rfl
  rw [hExt]
  refine ⟨IsNMExt.comp_equiv (Ext := extT π ι2 eA cb El pre) ?_ eI, fun φ w => ?_⟩
  · rw [isNMExt_iff]
    intro X Y hX hY g h hgh
    obtain ⟨k, hkd⟩ : ∃ k : ℝ, k = (n : ℝ) - D := ⟨_, rfl⟩
    rw [← hkd] at hX hY
    have hnr : ((n : ℕ) : ℝ) = n1 + n3 + n4 + r + n5 := by exact_mod_cast hn_eq.symm
    have c1 : (Fintype.card (Bits n3 × Bits n4 × K × Bits n5) : ℝ) =
        2 ^ ((n : ℝ) - n1) := by
      simp only [Fintype.card_prod, card_bits, hcardK]
      rw [← pow_add, ← pow_add, ← pow_add, cast_two_pow]; congr 1; push_cast; linarith
    have c3 : (Fintype.card (L × Bits n4 × K × Bits n5) : ℝ) =
        2 ^ ((n : ℝ) - n3) := by
      simp only [Fintype.card_prod, card_bits, hcardK, hcardL]
      rw [← pow_add, ← pow_add, ← pow_add, cast_two_pow]; congr 1; push_cast; linarith
    have c4 : (Fintype.card (L × Bits n3 × K × Bits n5) : ℝ) =
        2 ^ ((n : ℝ) - 30 * n3) := by
      simp only [Fintype.card_prod, card_bits, hcardK, hcardL]
      rw [← pow_add, ← pow_add, ← pow_add, cast_two_pow]; congr 1; push_cast; linarith
    set s := (2 : ℝ) ^ ((n : ℝ) - n1) * 2 ^ (-k) with hsd
    have hs : ∀ l', (∑ x, if x.1 = l' then X.prob x else 0) ≤ s := fun l' => by
      have := marg_le (Equiv.refl _) X.prob hX l'; rwa [c1] at this
    have ht : ∀ l', (∑ y, if y.1 = l' then Y.prob y else 0) ≤ s := fun l' => by
      have := marg_le (Equiv.refl _) Y.prob hY l'; rwa [c1] at this
    let φ3 : Inp (L) (Bits n3) (Bits n4) (K) (Bits n5) ≃
        Bits n3 × (L × Bits n4 × K × Bits n5) :=
      { toFun := fun x => (x.2.1, (x.1, x.2.2)), invFun := fun v => (v.2.1, v.1, v.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    -- the fibres of the projections to the blocks `x₃` and `x₄`
    have fib : ∀ {β γ' : Type} [Fintype β] [DecidableEq β] [Fintype γ']
        (φ : Inp L (Bits n3) (Bits n4) K (Bits n5) ≃ β × γ') (b : β),
        ((univ.filter fun x => (φ x).1 = b).card : ℝ) ≤ Fintype.card γ' := fun φ b => by
      have := marg_le φ (fun _ => (1 : ℝ)) (M := 1) (fun _ => le_rfl) b
      rwa [mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    have hc3 : ∀ b, ((univ.filter fun x : Inp L (Bits n3) (Bits n4) K (Bits n5) =>
        x.2.1 = b).card : ℝ) ≤ 2 ^ ((n : ℝ) - n3) := fun b => by
      have := fib φ3 b; rwa [c3] at this
    have hc4 : ∀ b, ((univ.filter fun x : Inp L (Bits n3) (Bits n4) K (Bits n5) =>
        x.2.2.1 = b).card : ℝ) ≤ 2 ^ ((n : ℝ) - 30 * n3) := fun b => by
      have := fib frontB4 b; rwa [c4] at this
    -- `ε_H = 2^{-ρn/100}`
    set εH := (2 : ℝ) ^ (-e) with hεHd
    have hεH0 : 0 < εH := by positivity
    have hlogH : Real.logb 2 (1 / εH) = e := by
      rw [hεHd, one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.logb_rpow (by norm_num)
        (by norm_num)]
    have hcO : (Fintype.card (Bits l) : ℝ) ≤ 2 ^ (l : ℝ) := by rw [card_bits, cast_two_pow]
    have hcB3 : (Fintype.card (Bits n3 × Bits n3) : ℝ) ≤ 2 ^ (2 * (n3 : ℝ)) := by
      rw [Fintype.card_prod, card_bits, ← pow_add, cast_two_pow]
      apply two_rpow_le; push_cast; linarith
    have hcN : (Fintype.card (L × L × K × K) : ℝ) ≤ 2 ^ (2 * (n1 : ℝ) + 2 * r) := by
      rw [hcardA, cast_two_pow]; apply two_rpow_le; push_cast [had]; exact le_rfl
    -- the min-entropy of `X₃`, `Y₃` given `A` (Step 2), and of `Y₄` given `J` (Step 4)
    have hk3 : 0.9 * (n3 : ℝ) ≤ k - (2 * (n1 : ℝ) + 2 * r) - Real.logb 2 (1 / εH) -
        ((n : ℝ) - n3) := by
      rw [hlogH, hkd, fn1]; linarith
    have hk4 : 0.9 * (n4 : ℝ) ≤ k - (2 * (n1 : ℝ) + 2 * r) - Real.logb 2 (1 / εH) -
        2 * (n3 : ℝ) - Real.logb 2 (1 / εH) - l - Real.logb 2 (1 / εH) - ((n : ℝ) - 30 * n3) := by
      rw [hlogH, hkd, hn4r, fn1]; linarith
    set B := (2 : ℝ) ^ (((r : ℝ) + n1) / 2) * s with hBd
    have hBst : (Fintype.card (K) : ℝ) * Fintype.card (L) * s * s ≤
        B ^ 2 := by
      rw [hcardK, hcardL, cast_two_pow, cast_two_pow, hBd, mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), rpow_mul_rpow]
      apply le_of_eq; push_cast; ring_nf
    have key := extT_nm π hπ hι2 eA.injective hcb hEle hpre hεcb0.le hεie0.le hεH0
      (by positivity) X Y hX hY hs ht hBst hc3 hc4 hcN hcB3 hcO hk3 hk4 g h hgh
    refine le_trans (mul_le_mul_of_nonneg_left key (by norm_num)) ?_
    have hcK : (Fintype.card (K) : ℝ) = 2 ^ (r : ℝ) := by
      rw [hcardK, cast_two_pow]
    rw [fn1] at hBd hsd
    exact error_arith_flat (n := n) (r := r) (Dm := Dm) (by linarith) fr' fr fD
      (Nat.cast_nonneg _) (by exact_mod_cast hDm') h2n heC (by rw [hsd, hkd]) hBd hεcbd hεied
      hεHd hcK
  · have h1 := extT_count π ι2 eA cb El pre hElf φ w
    rw [card_bits, card_bits, card_bits] at h1
    rw [show 2 ^ (2 * shN4 n + 2 * flN5 C n) = (2 ^ n4) ^ 2 * (2 ^ n5) ^ 2 by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring, ← h1]
    congr 1
    simp only [Finset.card_filter]
    exact Fintype.sum_equiv (eI.prodCongr eI) _ _ fun xy => rfl


end Explicit

end Cnmc
