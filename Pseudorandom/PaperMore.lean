/-
# Theorem 4.3 with all its clauses and no hypothesis, and its rates

* `theorem_4_3_closed_full`, `theorem_4_3_b_closed_full`: the theorems `theorem_4_3_full` and
  `theorem_4_3_b_full` for the functions of (L1), (L1♭), (L2) that are defined and proved in Lean;
* `theorem_4_3_closed_full_primes`: `theorem_4_3_closed_full` for every choice of the primes of the
  variant of (L1), with the same constants; `remark_4_5_closed`: the adversary may choose the
  primes (the form of Remark 4.5 for this variant);
* `rate_4_3`, `rate_4_3_b`: the last paragraph of Theorem 4.3, stated only with the definitions of
  Section 2. The code of (a) has messages of `Ω(n)` bits and error `2^{-Ω(n)}` against `2^{Ω(n)}`
  queries. The code of (b) has messages of `Θ(n/log n)` bits and error `2^{-Ω(n/log n)}` against
  `2^{Ω(n/log n)}` queries. The codewords have `3n` bits, so the rates are `Ω(1)` and `Ω(1/log n)`.
-/
import CnmcLean.PaperTheoremsMore
import Pseudorandom.Li51.PaperLi
import Pseudorandom.Li17.PaperFlat

open Finset Filter Cnmc Cnmc.Explicit Prob.Li51 Prob.L17

namespace Paper

/-- **`theorem_4_3_full` with no hypothesis**, for the functions `liFam` and `hashFam`: `theorem_4_3_closed` with a
rational constant, an upper bound on `k`, and `ε(q) ≤ 2^{4-k}` for every `q ≤ 2^k`. -/
theorem theorem_4_3_closed_full :
    ∃ cmsg : ℚ, 0 < cmsg ∧ ∃ n₀ : ℕ,
    ∀ (KH : ℕ → Type) [∀ j, Field (KH j)] [∀ j, DecidableEq (KH j)]
      (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j)),
    ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 liC (3 * e)) ≃ L)
        (eK : Bits (shR liC (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊(cmsg : ℝ) * ((3 * e : ℕ) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExt liFam (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ (cmsg : ℝ) * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧ (k : ℝ) ≤ cmsg * ((3 * e : ℕ) : ℝ) ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        C.Dec = explicitDec eF Ext ∧
        (∀ μ, C.Enc μ = explicitEnc eF (paperSamp liFam (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)) μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) ∧
        ∀ q : ℕ, q ≤ 2 ^ k → C.IsSecure .superStrong q ((2 : ℝ) ^ (4 - (k : ℝ))) := by
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3_full (αie := 1 / 10) (Cie := 12) liC_gt liCv_pos
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₀, hn⟩ := h liFam.d₀ exists_hash_threshold.choose
  exact ⟨cmsg, h0, n₀, fun KH _ _ eH hH => hn liFam (hashFam KH eH hH) le_rfl le_rfl⟩

/-- **Theorem 4.3(a) with no hypothesis, for every choice of the primes** (the form of Remark 4.5
for the variant of (L1) defined in Lean): `theorem_4_3_closed_full` for the correlation breaker
`liFamP Q`, where `Q` chooses one prime in each window `(2^a, 2^{a+1}]` for each of its three uses
(the extractor of Theorem 4.4, the inner product, the levels of the somewhere condenser). The
constant `c_msg`, the threshold `n₀`, `k` and `ε(q)` are the same for every `Q`;
`theorem_4_3_closed_full` is the case `Q = LiPrimes.least`. -/
theorem theorem_4_3_closed_full_primes :
    ∃ cmsg : ℚ, 0 < cmsg ∧ ∃ n₀ : ℕ, ∀ Q : LiPrimes,
    ∀ (KH : ℕ → Type) [∀ j, Field (KH j)] [∀ j, DecidableEq (KH j)]
      (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j)),
    ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 liC (3 * e)) ≃ L)
        (eK : Bits (shR liC (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊(cmsg : ℝ) * ((3 * e : ℕ) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExt (liFamP Q) (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ (cmsg : ℝ) * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧ (k : ℝ) ≤ cmsg * ((3 * e : ℕ) : ℝ) ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        C.Dec = explicitDec eF Ext ∧
        (∀ μ, C.Enc μ = explicitEnc eF (paperSamp (liFamP Q) (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)) μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) ∧
        ∀ q : ℕ, q ≤ 2 ^ k → C.IsSecure .superStrong q ((2 : ℝ) ^ (4 - (k : ℝ))) := by
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3_full (αie := 1 / 10) (Cie := 12) liC_gt liCv_pos
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₀, hn⟩ := h liD0 exists_hash_threshold.choose
  exact ⟨cmsg, h0, n₀, fun Q KH _ _ eH hH => hn (liFamP Q) (hashFam KH eH hH) le_rfl le_rfl⟩

/-- The code of Theorem 4.3(a) for the variant of (L1) defined in Lean, in which the public string is
the choice `Q` of the primes, sampled from `P`. -/
noncomputable def liPrimesCode {αie Cie : ℝ} (F2 : IEFam αie Cie) {e k : ℕ} {F : Type} [Field F]
    [DecidableEq F] (eF : Bits e ≃ F) {L K : Type} [Field L] [Field K]
    (eL : Bits (shN1 liC (3 * e)) ≃ L) (eK : Bits (shR liC (3 * e)) ≃ K) (P : PMF LiPrimes) :
    CRSCode LiPrimes (fun _ : Fin 3 => Bits (3 * e)) (Bits k) where
  Gen := P
  Enc Q := explicitEnc eF (paperSamp (liFamP Q) F2 (3 * e) eL eK (19 * k + k))
  Dec Q := explicitDec eF (paperExt (liFamP Q) F2 (3 * e) eL eK (19 * k + k))

/-- **Remark 4.5 for the variant of (L1) defined in Lean, with no hypothesis**: the adversary may
choose the primes. For every law `P` on the choices `Q` of the primes, the code whose public string
is `Q ← P` is correct and, for every `q`, `(q, ε(q))`-secure against adversaries that know `Q`, with
the `c_msg`, `n₀` and `ε(q)` of `theorem_4_3_closed_full_primes`. -/
theorem remark_4_5_closed :
    ∃ cmsg : ℚ, 0 < cmsg ∧ ∃ n₀ : ℕ,
    ∀ (KH : ℕ → Type) [∀ j, Field (KH j)] [∀ j, DecidableEq (KH j)]
      (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j)),
    ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 liC (3 * e)) ≃ L)
        (eK : Bits (shR liC (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊(cmsg : ℝ) * ((3 * e : ℕ) : ℝ)⌋₊
      ∀ P : PMF LiPrimes,
        (liPrimesCode (k := k) (hashFam KH eH hH) eF eL eK P).IsCorrect 0 ∧
        ∀ q : ℕ, (liPrimesCode (k := k) (hashFam KH eH hH) eF eL eK P).IsSecure .superStrong q
          (min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  obtain ⟨cmsg, h0, n₀, h⟩ := theorem_4_3_closed_full_primes
  refine ⟨cmsg, h0, n₀, fun KH _ _ eH hH e he F _ _ eF hF L K _ _ eL eK hL hK P => ?_⟩
  have key := fun Q : LiPrimes => h Q KH eH hH e he F eF hF L K eL eK hL hK
  have hgood : (1 : ℝ) - 0 ≤ (P.toOuterMeasure Set.univ).toReal := by
    rw [(PMF.toOuterMeasure_apply_eq_one_iff P _).2 (Set.subset_univ _)]; simp
  refine ⟨(liPrimesCode (hashFam KH eH hH) eF eL eK P).isCorrect_of_good Set.univ hgood
    fun Q _ => ?_, fun q => ?_⟩
  · obtain ⟨-, -, -, D, hD, hE, -⟩ := key Q
    exact ⟨D, funext hE, hD⟩
  · rw [← zero_add (min 1 _)]
    refine (liPrimesCode (hashFam KH eH hH) eF eL eK P).isSecure_of_good .superStrong Set.univ
      (by positivity) hgood fun Q _ => ?_
    obtain ⟨-, -, -, D, hD, hE, -, hs, -⟩ := key Q
    exact ⟨D, funext hE, hD, hs q⟩

/-- **`theorem_4_3_b_full` with no hypothesis**, for the functions `cb17Fam` and `hashFam`: `theorem_4_3_b_closed` with a
rational constant, an upper bound on `k`, and `ε(q) ≤ 2^{4-k}` for every `q ≤ 2^k`. -/
theorem theorem_4_3_b_closed_full :
    ∃ cmsg : ℚ, 0 < cmsg ∧ ∃ n₀ : ℕ,
    ∀ (KH : ℕ → Type) [∀ j, Field (KH j)] [∀ j, DecidableEq (KH j)]
      (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j)),
    ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (flN1 C17 (3 * e)) ≃ L)
        (eK : Bits (flR C17 (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊(cmsg : ℝ) * (flE C17 (3 * e) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExtFlat cb17Fam (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ (cmsg : ℝ) * (flE C17 (3 * e) : ℝ) / 2 ≤ k ∧ (k : ℝ) ≤ cmsg * (flE C17 (3 * e) : ℝ) ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        C.Dec = explicitDec eF Ext ∧
        (∀ μ, C.Enc μ = explicitEnc eF (paperSampFlat cb17Fam (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)) μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) ∧
        ∀ q : ℕ, q ≤ 2 ^ k → C.IsSecure .superStrong q ((2 : ℝ) ^ (4 - (k : ℝ))) := by
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3_b_full (αie := 1 / 10) (Cie := 12) C17_gt cv17_pos
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₀, hn⟩ := h cb17Fam.d₀ exists_hash_threshold.choose
  exact ⟨cmsg, h0, n₀, fun KH _ _ eH hH => hn cb17Fam (hashFam KH eH hH) le_rfl le_rfl⟩

/-- **The rate of case (a) of Theorem 4.3.** There is a constant `c > 0` such that, for all large
`n ∈ 3ℕ`, there is a code with three states of `n` bits and messages of `k ≥ cn` bits, that is
`(q, 2^{-cn})`-secure against the super-strong oracle for every `q ≤ 2^{cn}`. -/
theorem rate_4_3 :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 3 ∣ n → n₀ ≤ n →
      ∃ (k : ℕ) (C : Code (fun _ : Fin 3 => Bits n) (Bits k)), c * n ≤ k ∧
        ∀ q : ℕ, (q : ℝ) ≤ (2 : ℝ) ^ (c * n) → C.IsSecure .superStrong q ((2 : ℝ) ^ (-(c * n))) := by
  obtain ⟨cmsg, h0, n₀, h⟩ := theorem_4_3_exists_li
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (ev_lin 16 cmsg h0)
  refine ⟨cmsg / 4, by positivity, max n₀ n₁, fun n h3 hn => ?_⟩
  obtain ⟨k, C, -, hk, -, hs⟩ := h n h3 (le_of_max_le_left hn)
  have h16 := h1 n (le_of_max_le_right hn)
  refine ⟨k, C, by linarith, fun q hq μ₀ μ₁ hne A => ?_⟩
  have hq' : q ≤ 2 ^ k := by
    have : (q : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) :=
      hq.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    rw [Real.rpow_natCast] at this; exact_mod_cast this
  exact (hs q hq' μ₀ μ₁ hne A).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

/-- **The rate of case (b) of Theorem 4.3.** There are constants `c₁, c₂ > 0` such that, for all large
`n ∈ 3ℕ`, there is a code with three states of `n` bits and messages of `k` bits, where
`c₁ n/log₂ n ≤ k ≤ c₂ n/log₂ n`, that is `(q, 2^{-c₁ n/log₂ n})`-secure against the super-strong oracle
for every `q ≤ 2^{c₁ n/log₂ n}`. -/
theorem rate_4_3_b :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 3 ∣ n → n₀ ≤ n →
      ∃ (k : ℕ) (C : Code (fun _ : Fin 3 => Bits n) (Bits k)),
        c₁ * (n / Real.logb 2 n) ≤ k ∧ (k : ℝ) ≤ c₂ * (n / Real.logb 2 n) ∧
        ∀ q : ℕ, (q : ℝ) ≤ (2 : ℝ) ^ (c₁ * (n / Real.logb 2 n)) →
          C.IsSecure .superStrong q ((2 : ℝ) ^ (-(c₁ * (n / Real.logb 2 n)))) := by
  obtain ⟨cmsg, h0, n₀, h⟩ := theorem_4_3_b_exists
  have hC0 : 0 < C17 := by linarith [C17_gt]
  have hσ := flσ_pos hC0
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 ((ev_flE_ge hC0 (16 / cmsg)).and (ev_flE_ge hC0 1))
  refine ⟨cmsg * flσ C17 / 16, cmsg * flσ C17, by positivity, by positivity, max n₀ (max n₁ 2),
    fun n h3 hn => ?_⟩
  obtain ⟨k, C, hk0, -, hk, -, hs⟩ := h n h3 (le_of_max_le_left hn)
  obtain ⟨h16, hE1⟩ := h1 n (le_of_max_le_left (le_of_max_le_right hn))
  have hn2 : 2 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  rw [div_le_iff₀ h0] at h16
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- `E` is between `σn/(4 log n)` and `σn/log n`
  have hlog : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn0, Real.rpow_one]; exact_mod_cast hn2
  have hL1 := flL_le n hn2
  have hL2 := logb_le_flL n (by omega)
  have hL0 : (0 : ℝ) < flL n := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = (n : ℝ) / Real.logb 2 n := ⟨_, rfl⟩
  have hup : (flE C17 n : ℝ) ≤ flσ C17 * T := by
    have e1 : (flE C17 n : ℝ) * Real.logb 2 n ≤ flσ C17 * n :=
      (mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg _)).trans (flE_upper hC0 n hn2)
    rw [hT, ← mul_div_assoc, le_div_iff₀ (by linarith)]; exact e1
  have hlow : flσ C17 * T / 4 ≤ flE C17 n := by
    have e1 := flE_lower C17 n
    have e2 : flσ C17 * T / 2 ≤ flσ C17 * n / flL n := by
      rw [hT, ← mul_div_assoc, div_div]
      exact div_le_div_of_nonneg_left (by positivity) hL0 (by linarith)
    linarith
  rw [← hT]
  have hlow' : cmsg * flσ C17 / 16 * T ≤ cmsg * flE C17 n / 4 := by
    have := mul_le_mul_of_nonneg_left hlow h0.le
    linarith
  have hk8 : (8 : ℝ) ≤ k := by linarith
  refine ⟨k, C, by linarith, ?_, fun q hq μ₀ μ₁ hne A => ?_⟩
  · have e1 : (k : ℝ) ≤ cmsg * flE C17 n := by rw [hk0]; exact Nat.floor_le (by positivity)
    have := mul_le_mul_of_nonneg_left hup h0.le
    linarith
  · have hq' : q ≤ 2 ^ k := by
      have : (q : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) :=
        hq.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      rw [Real.rpow_natCast] at this; exact_mod_cast this
    exact (hs q hq' μ₀ μ₁ hne A).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

end Paper
