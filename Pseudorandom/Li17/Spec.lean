import Pseudorandom.Li17.Family
import Pseudorandom.Li51.Strong

open Finset Cnmc Cnmc.Explicit

namespace Prob

namespace L17

lemma geom4 (j : ℕ) : 3 * ∑ i ∈ range j, (4 : ℝ) ^ i = 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

lemma hA_real (U j : ℕ) : (hA U j : ℝ) = 165 * U * 4 ^ j + 6 * U := by unfold hA; push_cast; ring
lemma hB_real (U j : ℕ) : (hB U j : ℝ) = 330 * U * 4 ^ j + 6 * U := by unfold hB; push_cast; ring
lemma aL_real (U j : ℕ) : (aL U j : ℝ) = 330 * U * 4 ^ j + 12 * U := by
  unfold aL; push_cast; rw [hA_real]; ring
lemma bL_real (U j : ℕ) : (bL U j : ℝ) = 660 * U * 4 ^ j + 12 * U := by
  unfold bL; push_cast; rw [hB_real]; ring

lemma pow4_mono {J j : ℕ} (h : j ≤ J) : (4 : ℝ) ^ j ≤ 4 ^ J := pow_le_pow_right₀ (by norm_num) h

lemma J_le_pow4 (J : ℕ) : (J : ℝ) ≤ 4 ^ J := by
  have : J < 4 ^ J := Nat.lt_pow_self (by norm_num)
  exact_mod_cast this.le

/-- The entropy budget of the growth, `R♯` side. -/
lemma growth_R {U d J ℓ : ℕ} (hJ : 5000 * ((U : ℝ) * 4 ^ J) ≤ gm d)
    (hG : 30000000 * (((ℓ : ℝ) + 1) * U) + 100 * U + 10 ≤ (gm d : ℝ) / 2) :
    ∀ j ≤ J, kG d (hA U j) + U ≤ (4 * (gm d : ℝ) - 3 - 2 * ((2 * ℓ + 1 : ℕ) : ℝ) * (nR U : ℝ)) -
      ∑ i ∈ range j, 2 * (bL U i : ℝ) - bL U j := by
  intro j hj
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have h4 := pow4_mono (J := J) hj
  have hp : (U : ℝ) * 4 ^ j ≤ U * 4 ^ J := mul_le_mul_of_nonneg_left h4 hU0
  have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
  have hJ4 := J_le_pow4 J
  have hUj : (U : ℝ) * j ≤ U * 4 ^ J := mul_le_mul_of_nonneg_left (hjJ.trans hJ4) hU0
  have hle : hA U j ≤ gm d := by
    have : (hA U j : ℝ) ≤ gm d := by rw [hA_real]; nlinarith
    exact_mod_cast this
  unfold kG; rw [if_pos hle]
  have hs : ∑ i ∈ range j, 2 * (bL U i : ℝ) = 1320 * U * (∑ i ∈ range j, (4 : ℝ) ^ i) + 24 * U * j := by
    simp_rw [bL_real]
    rw [mul_sum, show (24 : ℝ) * U * j = ∑ _i ∈ range j, 24 * (U : ℝ) by simp; ring,
      ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hg := geom4 j
  rw [hs, hA_real, bL_real]
  have hnR : (nR U : ℝ) = 7200000 * U := by unfold nR; push_cast; ring
  rw [hnR]; push_cast
  nlinarith

/-- The entropy budget of the growth, `S♯` side. -/
lemma growth_S {U d J ℓ : ℕ} (hJ : 5000 * ((U : ℝ) * 4 ^ J) ≤ gm d)
    (hG : 30000000 * (((ℓ : ℝ) + 1) * U) + 100 * U + 10 ≤ (gm d : ℝ) / 2) :
    ∀ j ≤ J, kG d (hB U j) + U ≤ (4 * (gm d : ℝ) - 2 - aL U 0) -
      ∑ i ∈ range j, ((aL U i : ℝ) + aL U (i + 1)) - aL U j - aL U (j + 1) := by
  intro j hj
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have h4 := pow4_mono (J := J) hj
  have hp : (U : ℝ) * 4 ^ j ≤ U * 4 ^ J := mul_le_mul_of_nonneg_left h4 hU0
  have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
  have hJ4 := J_le_pow4 J
  have hUj : (U : ℝ) * j ≤ U * 4 ^ J := mul_le_mul_of_nonneg_left (hjJ.trans hJ4) hU0
  have hle : hB U j ≤ gm d := by
    have : (hB U j : ℝ) ≤ gm d := by rw [hB_real]; nlinarith
    exact_mod_cast this
  unfold kG; rw [if_pos hle]
  have hs : ∑ i ∈ range j, ((aL U i : ℝ) + aL U (i + 1)) =
      1650 * U * (∑ i ∈ range j, (4 : ℝ) ^ i) + 24 * U * j := by
    simp_rw [aL_real]
    rw [mul_sum, show (24 : ℝ) * U * j = ∑ _i ∈ range j, 24 * (U : ℝ) by simp; ring,
      ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
  have hg := geom4 j
  rw [hs, hB_real, aL_real, aL_real, aL_real, pow_succ]
  push_cast
  nlinarith

/-! ### Level 0 -/

lemma nqL_vals (U : ℕ) : nqL 1 1 U (aL U 0) 0 = 901677 * U + 5108 ∧
    nqL 1 1 U (aL U 0) 1 = 25041 * U + 140 ∧ nqL 1 1 U (aL U 0) 2 = 690 * U + 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [nqL, nqR, aL, hA] <;> ring

lemma lvl0_n {U : ℕ} (hU : 1 ≤ U) : nqL 1 1 U (aL U 0) 0 ≤ nS U ∧ nqL 1 1 U (aL U 0) 0 ≤ nR U := by
  rw [(nqL_vals U).1]; unfold nS mS nR; constructor <;> omega

lemma lvl0_kx0 {U : ℕ} (hU : 1 ≤ U) :
    2 + ∑ i ∈ range (2 * 1), (2 + 4 * (1 : ℕ)) * (2 * ((bB 1 1 U (aL U 0) i : ℝ) + 1)) +
      6 * U + (1 + (1 : ℕ)) * (aL U 0 : ℝ) ≤ (nS U : ℝ) - 2 := by
  have h := nqL_vals U
  simp only [Nat.reduceMul, sum_range_succ, sum_range_zero, bB, bC, bE, zero_add]
  rw [h.2.1, h.2.2]
  simp only [aL, hA, nS, mS, pow_zero, mul_one]
  push_cast
  have : (1 : ℝ) ≤ U := by exact_mod_cast hU
  linarith

lemma lvl0_ny {U : ℕ} (hU : 1 ≤ U) :
    3 + 2 * ∑ i ∈ range (2 * 1), ((1 + (1 : ℕ)) * (nqL 1 1 U (aL U 0) i : ℝ) +
      2 * (2 * ((bA 1 1 U (aL U 0) i : ℝ) + 1) + (1 : ℕ) * (2 * ((bA 1 1 U (aL U 0) i : ℝ) + 1))) +
      (1 : ℕ) * (nqL 1 1 U (aL U 0) (i + 1) : ℝ)) + 3 * U ≤ nR U := by
  have h := nqL_vals U
  simp only [Nat.reduceMul, sum_range_succ, sum_range_zero, bA, bB, bC, bE, zero_add]
  rw [h.1, h.2.1, h.2.2]
  simp only [nR]
  push_cast
  have : (1 : ℝ) ≤ U := by exact_mod_cast hU
  linarith

/-! ### Lengths -/

lemma seg_eq {d a b : ℕ} (h : d = a + b) (x : BS d) : seg x a b = (splitBits a b h x).2 := by
  funext i; rw [splitBits_snd, seg_of_lt]

lemma mZ_eq (U ℓ : ℕ) : mZ U ℓ = 84540040 * ((ℓ + 1) * U) := by unfold mZ nS mS nR; ring

/-- The length conditions, from `d ≥ 10^{11} (ℓ + 1) U`. -/
lemma lens {U ℓ d : ℕ} (hU : 1 ≤ U) (hdl : 100000000000 * ((ℓ + 1) * U) ≤ d) :
    L1 d ≤ d ∧ mz U ℓ d ≤ qb d + 1 ∧ nR U + 3 * U ≤ L2 d ∧ nS U + 3 * U ≤ L2 d ∧
    4 * gm d + 3 * U ≤ L2 d ∧ nR U ≤ d ∧ aL U 0 ≤ d ∧ mS U ≤ d ∧ mZ U ℓ ≤ d ∧ nS U ≤ d ∧
    nR U / 2 ≤ mZ U ℓ ∧ nS U / 2 ≤ mZ U ℓ ∧ 2 * (nR U + 3 * U - 1 + 1) ≤ nZc U ℓ ∧
    2 * (nS U + 3 * U - 1 + 1) ≤ nZc U ℓ ∧ 2 * (69 * U - 1 + 1) ≤ aL U 0 ∧ 1 ≤ gm d := by
  have hP : U ≤ (ℓ + 1) * U := Nat.le_mul_of_pos_left U (by omega)
  have hmZ := mZ_eq U ℓ
  have hA0 : aL U 0 = 342 * U := by unfold aL hA; simp; ring
  unfold mz nZc nZs bH L2 L1 qb gm nR nS mS at *
  rw [hA0]
  omega

lemma lens2 {U ℓ d : ℕ} (hU : 1 ≤ U) (hdl : 100000000000 * ((ℓ + 1) * U) ≤ d) :
    20 * (mz U ℓ d + U) + 2 * d + 20 ≤ 20 * (qb d + 1) := by
  have hP : U ≤ (ℓ + 1) * U := Nat.le_mul_of_pos_left U (by omega)
  have hmZ := mZ_eq U ℓ
  unfold mz nZc nZs bH qb gm at *
  omega

lemma lens3 {U ℓ d : ℕ} (hU : 1 ≤ U) (hdl : 100000000000 * ((ℓ + 1) * U) ≤ d) :
    10 * L1 d ≤ 3 * d ∧ 400 * gm d ≤ d ∧ d < 400 * gm d + 400 := by
  have hP : U ≤ (ℓ + 1) * U := Nat.le_mul_of_pos_left U (by omega)
  unfold L1 qb gm
  omega

/-! ### The main estimate -/

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 8000000 in
/-- **The concrete correlation breaker** for the parameters `U, ℓ, d, J`. -/
theorem cb17_dev {U ℓ d J : ℕ} (hU : 64 ≤ U) (hd : Real.logb 2 d ≤ U)
    (hdl : 100000000000 * ((ℓ + 1) * U) ≤ d) (hJ : 5000 * ((U : ℝ) * 4 ^ J) ≤ gm d)
    (hη : eta U * (100000 * ((ℓ : ℝ) + 1) * 9 ^ ℓ) ≤ 1)
    (PX PY : FinDist (BS d × BS d))
    (hX : ∀ b, ∑ b', PX.prob (b, b') ≤ (2 : ℝ) ^ (-(0.9 * (d : ℝ))))
    (hY : ∀ b, ∑ b', PY.prob (b, b') ≤ (2 : ℝ) ^ (-(0.9 * (d : ℝ))))
    {a : ℕ} (α α' : Fin a → Bool) (hα : α ≠ α') (ha : a ≤ 2 ^ ℓ) :
    dev (prodW PX PY) (fun ω => cb17 U ℓ d J ω.1.1 ω.2.1 α)
      (fun ω => (cb17 U ℓ d J ω.1.2 ω.2.2 α', ω.2)) ≤
      eta U * (458 * J + 2000 + 15104 * ((ℓ : ℝ) + 1) * 9 ^ ℓ) := by
  have hU1 : 1 ≤ U := by omega
  obtain ⟨hL1, hmz, hLR, hLS, hLg, hnRd, haLd, hmSd, hmZd, hnSd, hmR, hmS, hpR, hpS, hpl, hgm⟩ :=
    lens hU1 hdl
  set P := prodW PX PY with hPdef
  have hP : ∀ ω, 0 ≤ P ω := prodW_nonneg PX PY
  have hM1 : mass P = 1 := mass_prodW PX PY
  have hI : Indep P (fun ω : (BS d × BS d) × (BS d × BS d) => ω.1) (fun ω => ω.2) := indep_prodW PX PY
  -- the advice
  obtain ⟨i0, hi0⟩ : ∃ i, α i ≠ α' i := by
    by_contra h; push_neg at h; exact hα (funext h)
  have hh0 : i0.val < 2 ^ ℓ := lt_of_lt_of_le i0.isLt ha
  have hadv : advOf α i0.val ≠ advOf α' i0.val := by
    simp only [advOf, dif_pos i0.isLt]; exact hi0
  -- the slices
  have hsplit : d = L1 d + L2 d := by unfold L2; omega
  set esp := splitBits (L1 d) (L2 d) hsplit with hesp
  have hs1 : ∀ x : BS d, (prefixBits x : BS (L1 d)) = (esp x).1 := fun x => prefixBits_eq hsplit x
  have hs2 : ∀ x : BS d, seg x (L1 d) (L2 d) = (esp x).2 := fun x => seg_eq hsplit x
  -- min-entropy
  have hXm : MinEnt P (fun ω => ω.1.1) (0.9 * d) := minEnt_prodW_fst PX PY hX
  have hYm : MinEnt P (fun ω => ω.2.1) (0.9 * d) := minEnt_prodW_snd PX PY hY
  set k1 : ℝ := 0.9 * d - L2 d with hk1
  have hX1 : MinEnt P (fun ω => (prefixBits ω.1.1 : BS (L1 d))) k1 := by
    have := minEnt_slice1 hP esp hXm
    simp only [← hs1] at this; exact this
  have hY1 : MinEnt P (fun ω => (prefixBits ω.2.1 : BS (L1 d))) k1 := by
    have := minEnt_slice1 hP esp hYm
    simp only [← hs1] at this; exact this
  set kY2 : ℝ := 0.9 * d - L1 d - L1 d with hkY2
  have hY2 : CondMinEnt P (fun ω => seg ω.2.1 (L1 d) (L2 d))
      (fun ω => ((prefixBits ω.2.1 : BS (L1 d)), (prefixBits ω.2.2 : BS (L1 d)))) kY2 := by
    have := condMinEnt_slice2 hP esp (fun ω => (prefixBits ω.2.2 : BS (L1 d))) (le_of_eq (card_BS _)) hYm
    simp only [← hs1, ← hs2] at this; exact this
  have hX2 : CondMinEnt P (fun ω => seg ω.1.1 (L1 d) (L2 d))
      (fun ω => ((prefixBits ω.1.1 : BS (L1 d)), (prefixBits ω.1.2 : BS (L1 d)))) kY2 := by
    have := condMinEnt_slice2 hP esp (fun ω => (prefixBits ω.1.2 : BS (L1 d))) (le_of_eq (card_BS _)) hXm
    simp only [← hs1, ← hs2] at this; exact this
  -- the inner product
  set DZ : ℝ := (1 / 2) * ((2 : ℝ) ^ (mz U ℓ d : ℝ) * 2 ^ ((qb d + 1 : ℕ) : ℝ) *
    (2 : ℝ) ^ (-((k1 + k1) / 2))) * mass P with hDZ
  have hZ1 : dev P (fun ω => zf U ℓ d (prefixBits ω.1.1) (prefixBits ω.2.1))
      (fun ω => ((prefixBits ω.2.1 : BS (L1 d)), (prefixBits ω.2.2 : BS (L1 d)))) ≤ DZ := by
    have hI1 : Indep P (fun ω => (prefixBits ω.1.1 : BS (L1 d)))
        (fun ω => ((prefixBits ω.2.1 : BS (L1 d)), (prefixBits ω.2.2 : BS (L1 d)))) :=
      indep_comp (fun x : BS d × BS d => (prefixBits x.1 : BS (L1 d)))
        (fun y : BS d × BS d => ((prefixBits y.1 : BS (L1 d)), (prefixBits y.2 : BS (L1 d)))) hI
    exact ipZ_dev (qb d) (mz U ℓ d) hmz hP Prod.fst hI1 hX1 hY1
  have hZ2 : dev P (fun ω => zf U ℓ d (prefixBits ω.1.1) (prefixBits ω.2.1))
      (fun ω => ((prefixBits ω.1.1 : BS (L1 d)), (prefixBits ω.1.2 : BS (L1 d)))) ≤ DZ := by
    have hI2 : Indep P (fun ω => (prefixBits ω.2.1 : BS (L1 d)))
        (fun ω => ((prefixBits ω.1.1 : BS (L1 d)), (prefixBits ω.1.2 : BS (L1 d)))) :=
      indep_symm (indep_comp
        (fun x : BS d × BS d => ((prefixBits x.1 : BS (L1 d)), (prefixBits x.2 : BS (L1 d))))
        (fun y : BS d × BS d => (prefixBits y.1 : BS (L1 d))) hI)
    have e : (fun ω : (BS d × BS d) × (BS d × BS d) => zf U ℓ d (prefixBits ω.1.1) (prefixBits ω.2.1)) =
        fun ω => ipZ (qb d) (mz U ℓ d) (prefixBits ω.2.1)
          (Prod.fst ((prefixBits ω.1.1 : BS (L1 d)), (prefixBits ω.1.2 : BS (L1 d)))) := by
      funext ω; exact ipZ_comm _ _ _ _
    rw [e]; exact ipZ_dev (qb d) (mz U ℓ d) hmz hP Prod.fst hI2 hY1 hX1
  have hDZ0 : 0 ≤ DZ := by rw [hDZ]; positivity
  have hDZη : DZ ≤ eta U := by
    have h2 := lens2 hU1 hdl
    have h2r : 20 * ((mz U ℓ d : ℝ) + U) + 2 * d + 20 ≤ 20 * ((qb d + 1 : ℕ) : ℝ) := by
      exact_mod_cast h2
    have hL2r : (L2 d : ℝ) = d - L1 d := by unfold L2; rw [Nat.cast_sub hL1]
    have hL1r : (L1 d : ℝ) = 2 * ((qb d + 1 : ℕ) : ℝ) := by unfold L1; push_cast; ring
    have hE : (mz U ℓ d : ℝ) + ((qb d + 1 : ℕ) : ℝ) + -((k1 + k1) / 2) ≤ -(U : ℝ) := by
      rw [hk1, hL2r, hL1r]; linarith
    rw [hDZ, hM1, mul_one, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    unfold eta
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hE
    have h0 : (0 : ℝ) ≤ 2 ^ ((mz U ℓ d : ℝ) + ((qb d + 1 : ℕ) : ℝ) + -((k1 + k1) / 2)) := by
      positivity
    linarith
  -- real forms of the lengths
  obtain ⟨hL1d, hgm1, hgm2⟩ := lens3 hU1 hdl
  have hu1 : (64 : ℝ) ≤ U := by exact_mod_cast hU
  have hdlr : 100000000000 * (((ℓ : ℝ) + 1) * U) ≤ d := by exact_mod_cast hdl
  have hL1r : 10 * (L1 d : ℝ) ≤ 3 * d := by exact_mod_cast hL1d
  have hgmr : 400 * (gm d : ℝ) ≤ d ∧ (d : ℝ) < 400 * gm d + 400 :=
    ⟨by exact_mod_cast hgm1, by exact_mod_cast hgm2⟩
  have rnR : (nR U : ℝ) = 7200000 * U := by unfold nR; push_cast; ring
  have rnS : (nS U : ℝ) = 1254000 * U := by unfold nS mS; push_cast; ring
  have rmS : (mS U : ℝ) = 11000 * U := by unfold mS; push_cast; ring
  have rmZ : (mZ U ℓ : ℝ) = 84540040 * (((ℓ : ℝ) + 1) * U) := by rw [mZ_eq]; push_cast; ring
  have rnZc : (nZc U ℓ : ℝ) = 8 * (mZ U ℓ : ℝ) := by unfold nZc; push_cast; ring
  have rnR2 : ((nR U / 2 : ℕ) : ℝ) = 3600000 * U := by
    have : nR U / 2 = 3600000 * U := by unfold nR; omega
    rw [this]; push_cast; ring
  have rnS2 : ((nS U / 2 : ℕ) : ℝ) = 627000 * U := by
    have : nS U / 2 = 627000 * U := by unfold nS mS; omega
    rw [this]; push_cast; ring
  have rsR : ((2 * (nR U + 3 * U - 1 + 1) : ℕ) : ℝ) = 14400006 * U := by
    have : 2 * (nR U + 3 * U - 1 + 1) = 14400006 * U := by unfold nR; omega
    rw [this]; push_cast; ring
  have rsS : ((2 * (nS U + 3 * U - 1 + 1) : ℕ) : ℝ) = 2508006 * U := by
    have : 2 * (nS U + 3 * U - 1 + 1) = 2508006 * U := by unfold nS mS; omega
    rw [this]; push_cast; ring
  have raL0 : (aL U 0 : ℝ) = 342 * U := by rw [aL_real]; ring
  have r69 : ((2 * (69 * U - 1 + 1) : ℕ) : ℝ) = 138 * U := by
    have : 2 * (69 * U - 1 + 1) = 138 * U := by omega
    rw [this]; push_cast; ring
  have r33 : ((2 * (33 * U - 1 + 1) : ℕ) : ℝ) = 66 * U := by
    have : 2 * (33 * U - 1 + 1) = 66 * U := by omega
    rw [this]; push_cast; ring
  have r15 : ((2 * (15 * U - 1 + 1) : ℕ) : ℝ) = 30 * U := by
    have : 2 * (15 * U - 1 + 1) = 30 * U := by omega
    rw [this]; push_cast; ring
  have r6 : ((2 * (6 * U - 1 + 1) : ℕ) : ℝ) = 12 * U := by
    have : 2 * (6 * U - 1 + 1) = 12 * U := by omega
    rw [this]; push_cast; ring
  have hlu : 0 ≤ (ℓ : ℝ) * U := by positivity
  -- the entropy conditions
  have hkHR : ((nR U : ℝ) + 2 * U) + U ≤ kY2 - 1 - 2 * ((2 * ℓ : ℕ) : ℝ) * nR U := by
    rw [hkY2, rnR]; push_cast; nlinarith
  have hkBR : ((7 * mZ U ℓ + nR U / 2 : ℕ) : ℝ) + U ≤ nZc U ℓ - 2 -
      2 * (((2 * ℓ : ℕ) : ℝ) + 1) * ((2 * (nR U + 3 * U - 1 + 1) : ℕ) : ℝ) := by
    rw [rsR, rnZc]; push_cast; rw [rnR2, rmZ]; nlinarith
  have hkHS : ((nS U : ℝ) + 2 * U) + U ≤ kY2 - 1 - 2 * (ℓ : ℝ) * nS U := by
    rw [hkY2, rnS]; nlinarith
  have hkBS : ((7 * mZ U ℓ + nS U / 2 : ℕ) : ℝ) + U ≤ nZc U ℓ - 2 -
      2 * ((ℓ : ℝ) + 1) * ((2 * (nS U + 3 * U - 1 + 1) : ℕ) : ℝ) := by
    rw [rsS, rnZc]; push_cast; rw [rnS2, rmZ]; nlinarith
  have hkRs : (4 * (gm d : ℝ) + 2 * U) + U ≤ kY2 := by
    rw [hkY2]; nlinarith
  have hkw : ((2 * (33 * U - 1 + 1) + 2 * U : ℕ) : ℝ) + U ≤ nR U - 2 -
      ((2 * (33 * U - 1 + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_add, r33, rnR]; push_cast; nlinarith
  have hkq : ((2 * (15 * U - 1 + 1) + 2 * U : ℕ) : ℝ) + U ≤ aL U 0 - 2 -
      2 * ((2 * (69 * U - 1 + 1) : ℕ) : ℝ) - ((2 * (15 * U - 1 + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_add, r15, r69, raL0]; push_cast; nlinarith
  have hkr : ((2 * (6 * U - 1 + 1) + 2 * U : ℕ) : ℝ) + U ≤ nR U - 2 -
      ((2 * (6 * U - 1 + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_add, r6, rnR]; push_cast; nlinarith
  have hks : (114 * (mS U : ℝ) - ((mS U : ℝ) - 6 * U)) + U ≤ nS U - 2 - aL U 0 := by
    rw [rmS, rnS, raL0]; nlinarith
  -- the extractors, with the common error `e = 228 η`
  have hη0 := eta_pos U
  have h9 : (1 : ℝ) ≤ 9 ^ ℓ := one_le_pow₀ (by norm_num)
  have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hW1 : eta U * (((ℓ : ℝ) + 1)) ≤ eta U * (((ℓ : ℝ) + 1) * 9 ^ ℓ) := by
    apply mul_le_mul_of_nonneg_left _ hη0.le; nlinarith
  have hη1 : eta U * 100000 ≤ 1 := by nlinarith
  have h2s : (2 : ℝ) ^ (-(U : ℝ)) = eta U := rfl
  have m1 : eta U ≤ 228 * eta U := by linarith
  have m8 : 8 * (eta U + eta U) ≤ 228 * eta U := by linarith
  have m114 : 114 * (eta U + eta U) ≤ 228 * eta U := by linarith
  have m4 : 4 * (eta U + eta U) ≤ 228 * eta U := by linarith
  have hHR := (sext_HR hU1 hd hLR).mono_eps m1
  have hHS := (sext_HS hU1 hd hLS).mono_eps m1
  have hHsR := (sext_HsR hU1 hd hLg).mono_eps m1
  have hHsS := (sext_HsS hU1 hd hLg).mono_eps m1
  have hBHR := (sext_BHR hU1 hd hmZd hmR).mono_eps m8
  have hBHS := (sext_BHS hU1 hd hmZd hmS).mono_eps m8
  have hEw := (sext_Ew hU1 hd hnRd).mono_eps m1
  have hEq := (sext_Eq hU1 hd haLd).mono_eps m1
  have hEr := (sext_Er hU1 hd hnRd).mono_eps m1
  have hEs := (sext_Es hU1 hd hmSd).mono_eps m114
  have hER : ∀ j, IsSExt (ER U d j) (kG d (hA U j)) (228 * eta U) :=
    fun j => (sext_ER hU1 hd j).mono_eps m4
  have hES : ∀ j, IsSExt (ES U d j) (kG d (hB U j)) (228 * eta U) :=
    fun j => (sext_ES hU1 hd j).mono_eps m4
  -- the growth budgets
  have hG : 30000000 * (((ℓ : ℝ) + 1) * U) + 100 * U + 10 ≤ (gm d : ℝ) / 2 := by nlinarith
  have hkR := growth_R (ℓ := ℓ) hJ hG
  have hkS := growth_S (ℓ := ℓ) hJ hG
  have key := core_spec (e := 228 * eta U) (s := (U : ℝ)) (DZ := DZ) (kY2 := kY2) (kX2 := kY2)
    (nZc := (nZc U ℓ : ℝ)) (nRs := 4 * (gm d : ℝ)) (nSs := 4 * (gm d : ℝ))
    (kRx := fun j => kG d (hA U j)) (kSx := fun j => kG d (hB U j))
    (mσR := ((2 * (nR U + 3 * U - 1 + 1) : ℕ) : ℝ)) (mσS := ((2 * (nS U + 3 * U - 1 + 1) : ℕ) : ℝ))
    (mσ1 := ((2 * (69 * U - 1 + 1) : ℕ) : ℝ)) (mN := ((2 * (33 * U - 1 + 1) : ℕ) : ℝ))
    (mO := ((2 * (15 * U - 1 + 1) : ℕ) : ℝ)) (mT := ((2 * (6 * U - 1 + 1) : ℕ) : ℝ))
    hP hI
    (fun x => (prefixBits x.1 : BS (L1 d))) (fun x => (prefixBits x.2 : BS (L1 d)))
    (fun x => seg x.1 (L1 d) (L2 d)) (fun x => seg x.2 (L1 d) (L2 d))
    (fun y => (prefixBits y.1 : BS (L1 d))) (fun y => (prefixBits y.2 : BS (L1 d)))
    (fun y => seg y.1 (L1 d) (L2 d)) (fun y => seg y.2 (L1 d) (L2 d))
    (zf U ℓ d) (pc U ℓ d) (ps U ℓ d) (slR U ℓ) (HR U d) (BHR U ℓ) (slS U ℓ) (HS U d) (BHS U ℓ)
    (HsR U d) (HsS U d) U ℓ (sl U) (Ew U) (Eq U) (Er U) (Es U) (ER U d) (ES U d) J id
    (advOf α) (advOf α') hh0 hadv (by positivity)
    hZ1 hZ2 (fun r' => fst_fibre _ r') (fun r' => snd_fibre _ r') (by rw [hM1]; linarith) hY2 hX2
    (fun r' => prefix_fibre hpR r') hHR hBHR (card_BS _) (le_of_eq (card_BS _)) (by positivity)
    hkHR hkBR
    (fun r' => prefix_fibre hpS r') hHS hBHS (le_of_eq (card_BS _)) (by positivity)
    hkHS hkBS
    hHsR hkRs hHsS hkRs (by rw [card_BS]; push_cast; ring_nf) (by rw [card_BS]; push_cast; ring_nf)
    (logb_le_of_le hd hnSd) (logb_le_of_le hd hnRd) (lvl0_n hU1).1 (lvl0_n hU1).2
    (lvl0_kx0 hU1) (lvl0_ny hU1)
    (fun r' => prefix_fibre hpl r') hEw hEq hEr hEs
    (le_of_eq (card_BS _)) (le_of_eq (card_BS _)) (le_of_eq (card_BS _)) (le_of_eq (card_BS _))
    hkw hkq hkr hks hER hES hkR hkS (fun r' => equiv_fibre (Equiv.refl _) r')
    ?_ ?_ ?_
  rotate_left
  · rw [hM1, h2s]; nlinarith
  · intro j hj
    rw [hM1, h2s]
    have hS0 : 0 ≤ 9 ^ 1 * (4 * eta U * 1 + 3 * (((228 * eta U + eta U) * 1 + 3 * DZ) +
        ((228 * eta U + eta U) * 1 + 3 * DZ))) + ((228 * eta U + eta U) * 1 + 3 * DZ) := by positivity
    have ht := treeErr_le hS0 (by positivity : (0 : ℝ) ≤ 4 * (228 * eta U + eta U) * 1)
      (by positivity : (0 : ℝ) ≤ (4 * ℓ + 1) * ((228 * eta U + eta U) * 1) + 3 * DZ) j
    have hSb : 9 ^ 1 * (4 * eta U * 1 + 3 * (((228 * eta U + eta U) * 1 + 3 * DZ) +
        ((228 * eta U + eta U) * 1 + 3 * DZ))) + ((228 * eta U + eta U) * 1 + 3 * DZ) +
        4 * (228 * eta U + eta U) * 1 + 6 * ((4 * ℓ + 1) * ((228 * eta U + eta U) * 1) + 3 * DZ) ≤
        15104 * (eta U * ((ℓ : ℝ) + 1)) := by nlinarith
    have h9j : (9 : ℝ) ^ j ≤ 9 ^ ℓ := pow_le_pow_right₀ (by norm_num) hj.le
    have h1 : treeErr (9 ^ 1 * (4 * eta U * 1 + 3 * (((228 * eta U + eta U) * 1 + 3 * DZ) +
        ((228 * eta U + eta U) * 1 + 3 * DZ))) + ((228 * eta U + eta U) * 1 + 3 * DZ))
        (4 * (228 * eta U + eta U) * 1) ((4 * ℓ + 1) * ((228 * eta U + eta U) * 1) + 3 * DZ) j ≤
        15104 * (eta U * (((ℓ : ℝ) + 1) * 9 ^ ℓ)) := by
      refine ht.trans ?_
      calc (9 : ℝ) ^ j * _ ≤ 9 ^ ℓ * (15104 * (eta U * ((ℓ : ℝ) + 1))) :=
            mul_le_mul h9j hSb (by positivity) (by positivity)
        _ = _ := by ring
    have h2 : 4 * ((4 * ℓ + 1) * ((228 * eta U + eta U) * 1) + 3 * DZ) ≤
        3664 * (eta U * ((ℓ : ℝ) + 1)) := by nlinarith
    nlinarith
  · rw [hM1, h2s]; nlinarith
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 1 <;> funext ω <;> simp only [coreOut_apply] <;> rfl
  · rw [hM1, h2s]
    have hS0 : 0 ≤ 9 ^ 1 * (4 * eta U * 1 + 3 * (((228 * eta U + eta U) * 1 + 3 * DZ) +
        ((228 * eta U + eta U) * 1 + 3 * DZ))) + ((228 * eta U + eta U) * 1 + 3 * DZ) := by positivity
    have ht := treeErr_le hS0 (by positivity : (0 : ℝ) ≤ 4 * (228 * eta U + eta U) * 1)
      (by positivity : (0 : ℝ) ≤ (4 * ℓ + 1) * ((228 * eta U + eta U) * 1) + 3 * DZ) ℓ
    have hSb : 9 ^ 1 * (4 * eta U * 1 + 3 * (((228 * eta U + eta U) * 1 + 3 * DZ) +
        ((228 * eta U + eta U) * 1 + 3 * DZ))) + ((228 * eta U + eta U) * 1 + 3 * DZ) +
        4 * (228 * eta U + eta U) * 1 + 6 * ((4 * ℓ + 1) * ((228 * eta U + eta U) * 1) + 3 * DZ) ≤
        15104 * (eta U * ((ℓ : ℝ) + 1)) := by nlinarith
    have h1 : treeErr (9 ^ 1 * (4 * eta U * 1 + 3 * (((228 * eta U + eta U) * 1 + 3 * DZ) +
        ((228 * eta U + eta U) * 1 + 3 * DZ))) + ((228 * eta U + eta U) * 1 + 3 * DZ))
        (4 * (228 * eta U + eta U) * 1) ((4 * ℓ + 1) * ((228 * eta U + eta U) * 1) + 3 * DZ) ℓ ≤
        15104 * (eta U * (((ℓ : ℝ) + 1) * 9 ^ ℓ)) := by
      refine ht.trans ?_
      calc (9 : ℝ) ^ ℓ * _ ≤ 9 ^ ℓ * (15104 * (eta U * ((ℓ : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hSb (by positivity)
        _ = _ := by ring
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    have e1 : eta U * (458 * J + 2000 + 15104 * ((ℓ : ℝ) + 1) * 9 ^ ℓ) =
        458 * (eta U * J) + 2000 * eta U + 15104 * (eta U * (((ℓ : ℝ) + 1) * 9 ^ ℓ)) := by ring
    have e2 : (2 * (J : ℝ) + 2) * ((228 * eta U + eta U) * 1) = 458 * (eta U * J) + 458 * eta U := by
      ring
    rw [e1, e2]
    linarith

end L17

end Prob
