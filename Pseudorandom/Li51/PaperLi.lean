/-
# Theorems 2.8 and 4.3 without the hypothesis (L1)

`Prob.Li51.liFam : CBFam liC liCv` is an explicit variant of the correlation breaker of [Li23, Lemma 5.1]
(`Pseudorandom/Li51/Family.lean`, proof in `Spec.lean`). Plugged into the theorems of
`CnmcLean/PaperTheorems.lean`, it removes the hypothesis (L1):

* `theorem_2_8_li`, `theorem_4_3_li`: Theorems 2.8 and 4.3 for the extractor `paperExt liFam F2`,
  for every family `F2` of (L2) (for instance the concrete `hashFam` of `Explicit/SeededExt.lean`);
* `theorem_2_8_exists_li`, `theorem_4_3_exists_li`: the existence statements with no hypothesis;
* `theorem_2_8_closed`, `theorem_4_3_closed`: Theorems 2.8 and 4.3 for the extractor
  `paperExt liFam (hashFam KH eH hH)`, which names both functions (the main statements to read).
-/
import CnmcLean.PaperTheorems
import CnmcLean.Explicit.Sampler
import CnmcLean.Explicit.Algorithms
import Pseudorandom.Li51.Spec

open Finset Cnmc Cnmc.Explicit Prob.Li51

namespace Paper

/-- **Theorem 2.8**, (i) and (ii), for the explicit correlation breaker `liFam`. -/
theorem theorem_2_8_li {αie Cie : ℝ} (hai0 : 0 < αie) (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 / 4 ∧ ∀ (F2 : IEFam αie Cie),
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, (l : ℝ) ≤ c * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (shN1 liC n) ≃ L) (eK : Bits (shR liC n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExt liFam F2 n eL eK l) ((1 - c) * n) ((2 : ℝ) ^ (-(c * n : ℝ))) ∧
      ∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
        FirstOne p.1 ∧ FirstOne p.2 ∧ paperExt liFam F2 n eL eK l p.1 p.2 = z).card * 2 ^ (l + 2) =
          2 ^ (2 * n) := by
  obtain ⟨c, h0, h1, h⟩ := theorem_2_8 liC_gt liCv_pos hai0 hai1 hCie
  exact ⟨c, h0, h1, fun F2 => h liFam F2⟩

/-- **Theorem 4.3** for the explicit correlation breaker `liFam`: no cited hypothesis is left. -/
theorem theorem_4_3_li {αie Cie : ℝ} (hai0 : 0 < αie) (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∀ (F2 : IEFam αie Cie), ∃ n₀ : ℕ, ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 liC (3 * e)) ≃ L)
        (eK : Bits (shR liC (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊cmsg * ((3 * e : ℕ) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExt liFam F2 (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ cmsg * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        (∀ γ μ, C.Dec γ = some μ ↔
          (∃ x y : SL2 F, γ = ![iota eF x, iota eF y, iota eF (x * y)]) ∧
            FirstOne (γ 0) ∧ FirstOne (γ 1) ∧ Ext (γ 0) (γ 1) = target μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3 liC_gt liCv_pos hai0 hai1 hCie
  exact ⟨cmsg, h0, fun F2 => h liFam F2⟩

/-- The existence part of Theorem 2.8, with no hypothesis. -/
theorem theorem_2_8_exists_li :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 / 4 ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, (l : ℝ) ≤ c * n →
      ∃ Ext : Bits n → Bits n → Bits l,
        IsNMExt Ext ((1 - c) * n) ((2 : ℝ) ^ (-(c * n : ℝ))) ∧
        ∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
          FirstOne p.1 ∧ FirstOne p.2 ∧ Ext p.1 p.2 = z).card * 2 ^ (l + 2) = 2 ^ (2 * n) :=
  theorem_2_8_exists liC_gt liCv_pos correlationBreaker_li

/-- The existence part of Theorem 4.3, with no hypothesis. -/
theorem theorem_4_3_exists_li :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 3 ∣ n → n₀ ≤ n →
      ∃ (k : ℕ) (C : Code (fun _ : Fin 3 => Bits n) (Bits k)),
        k = ⌊cmsg * (n : ℝ)⌋₊ ∧ cmsg * n / 2 ≤ k ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) ∧
        ∀ q : ℕ, q ≤ 2 ^ k → C.IsSecure .superStrong q ((2 : ℝ) ^ (4 - (k : ℝ))) :=
  theorem_4_3_exists liC_gt liCv_pos correlationBreaker_li

/-! ### The closed statements: both functions named

The extractor is `paperExt liFam (hashFam KH eH hH)`: the correlation breaker of (L1) is `liCB`
(through `liFam`) and the seeded extractor of (L2) is the hash `seededHash` (through `hashFam`).
As for the fields `F`, `L`, `K` of the code, the fields `KH j = 𝔽_{2^{j+1}}` of the hash and their
encodings `eH j` as bit strings are parameters: the statements hold for every choice. The constant
(`c`, `cmsg`) and the threshold `n₀` are chosen before the fields, as in the paper, where they are
absolute: they do not depend on the fields of the hash (the proof uses the hash only through its
threshold `exists_hash_threshold`, which does not mention the fields). -/

section Closed


/-- **Theorem 2.8, (i), (ii) and (iii) for every choice of the primes**: as `theorem_2_8_closed`, for the correlation breaker
`liFamP Q` built with any primes `Q` (one prime in each window `(2^a, 2^{a+1}]` for each of the
three uses: the extractor of Theorem 4.4, the inner product and the levels of the somewhere
condenser). The constant and the threshold `n₀` are the same for all `Q`. -/
theorem theorem_2_8_closed_primes :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 / 4 ∧ ∃ n₀ : ℕ, ∀ Q : LiPrimes,
    ∀ (KH : ℕ → Type) [∀ j, Field (KH j)] [∀ j, DecidableEq (KH j)]
      (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j)),
    ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, (l : ℝ) ≤ c * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (shN1 liC n) ≃ L) (eK : Bits (shR liC n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExt (liFamP Q) (hashFam KH eH hH) n eL eK l) ((1 - c) * n)
        ((2 : ℝ) ^ (-(c * n : ℝ))) ∧
      (∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
        FirstOne p.1 ∧ FirstOne p.2 ∧
          paperExt (liFamP Q) (hashFam KH eH hH) n eL eK l p.1 p.2 = z).card *
          2 ^ (l + 2) = 2 ^ (2 * n)) ∧
      ∀ z : Bits l, ∃ h : (onePre (paperExt (liFamP Q) (hashFam KH eH hH) n eL eK l) z).Nonempty,
        paperSamp (liFamP Q) (hashFam KH eH hH) n eL eK l z =
          unif (onePre (paperExt (liFamP Q) (hashFam KH eH hH) n eL eK l) z) h := by
  obtain ⟨c, h0, h1, h⟩ := theorem_2_8_unif (αie := 1 / 10) (Cie := 12) liC_gt liCv_pos
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₀, hn⟩ := h liD0 exists_hash_threshold.choose
  obtain ⟨n₁, hs⟩ := layout_sizes (C := liC) (by linarith [liC_gt])
  refine ⟨c, h0, h1, max n₀ n₁, fun Q KH _ _ eH hH n hn01 l hl L K _ _ eL eK hL hK => ?_⟩
  obtain ⟨hnm, hbal⟩ := hn (liFamP Q) (hashFam KH eH hH) le_rfl le_rfl n (le_of_max_le_left hn01)
    l hl
    L K eL eK hL hK
  obtain ⟨hlay, hr, hr1⟩ := hs n (le_of_max_le_right hn01)
  exact ⟨hnm, hbal, fun z => paperSamp_uniform (liFamP Q) KH eH hH eL eK l hlay hr hr1
    (oneBalanced_lastOne hbal) z⟩

/-- **Theorem 2.8**, (i), (ii) and (iii), for the extractor `paperExt liFam (hashFam KH eH hH)`.
(iii) is for the sampler `paperSamp` (`Explicit/Sampler.lean`): on input `z` it outputs a uniform
pair of `onePre Ext z`, the set of pairs in (ii). -/
theorem theorem_2_8_closed :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 / 4 ∧ ∃ n₀ : ℕ,
    ∀ (KH : ℕ → Type) [∀ j, Field (KH j)] [∀ j, DecidableEq (KH j)]
      (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j)),
    ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, (l : ℝ) ≤ c * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (shN1 liC n) ≃ L) (eK : Bits (shR liC n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExt liFam (hashFam KH eH hH) n eL eK l) ((1 - c) * n)
        ((2 : ℝ) ^ (-(c * n : ℝ))) ∧
      (∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
        FirstOne p.1 ∧ FirstOne p.2 ∧ paperExt liFam (hashFam KH eH hH) n eL eK l p.1 p.2 = z).card *
          2 ^ (l + 2) = 2 ^ (2 * n)) ∧
      ∀ z : Bits l, ∃ h : (onePre (paperExt liFam (hashFam KH eH hH) n eL eK l) z).Nonempty,
        paperSamp liFam (hashFam KH eH hH) n eL eK l z =
          unif (onePre (paperExt liFam (hashFam KH eH hH) n eL eK l) z) h := by
  obtain ⟨c0, h0, h1, n₀, h⟩ := theorem_2_8_closed_primes
  exact ⟨c0, h0, h1, n₀, h LiPrimes.least⟩

/-- **Theorem 4.3 for every choice of the primes**: as `theorem_4_3_closed`, for the correlation breaker
`liFamP Q` built with any primes `Q` (one prime in each window `(2^a, 2^{a+1}]` for each of the
three uses: the extractor of Theorem 4.4, the inner product and the levels of the somewhere
condenser). The constant and the threshold `n₀` are the same for all `Q`. -/
theorem theorem_4_3_closed_primes :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∃ n₀ : ℕ, ∀ Q : LiPrimes,
    ∀ (KH : ℕ → Type) [∀ j, Field (KH j)] [∀ j, DecidableEq (KH j)]
      (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j)),
    ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 liC (3 * e)) ≃ L)
        (eK : Bits (shR liC (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊cmsg * ((3 * e : ℕ) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExt (liFamP Q) (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ cmsg * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        C.Dec = explicitDec eF Ext ∧
        (∀ μ, C.Enc μ =
          explicitEnc eF (paperSamp (liFamP Q) (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)) μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3_unif (αie := 1 / 10) (Cie := 12) liC_gt liCv_pos
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₀, hn⟩ := h liD0 exists_hash_threshold.choose
  obtain ⟨n₁, hs⟩ := layout_sizes (C := liC) (by linarith [liC_gt])
  refine ⟨cmsg, h0, max n₀ n₁, fun Q KH _ _ eH hH e he F _ _ eF hF L K _ _ eL eK hL hK => ?_⟩
  obtain ⟨hk1, hk2, C, hdec, henc, hcnm⟩ := hn (liFamP Q) (hashFam KH eH hH) le_rfl le_rfl e
    (le_of_max_le_left he) F eF hF L K eL eK hL hK
  obtain ⟨hlay, hr, hr1⟩ := hs (3 * e) (le_of_max_le_right he)
  haveI := Fintype.ofEquiv _ eF
  haveI := hF.charP
  obtain ⟨hD, hE⟩ := code_algorithmic (by omega) hF _ _
    (fun μ => paperSamp_uniform (liFamP Q) KH eH hH eL eK _ hlay hr hr1
      (lastOne_of_code hk1 _ C hdec henc) (target μ)) C hdec henc
  exact ⟨hk1, hk2, C, hD, hE, henc, hcnm⟩

/-- **Theorem 4.3** for the explicit code built from `paperExt liFam (hashFam KH eH hH)`: no
hypothesis besides the parameters (fields and their encodings) of the construction. The decoder
and the encoder are the algorithms of Definition 4.2 (`explicitDec`, and `explicitEnc` with the
sampler `paperSamp` of Theorem 2.8(iii); `Explicit/Algorithms.lean`); the third clause is
Lemma C.23: the encoder outputs a uniform element of `Γ_μ = Dec⁻¹(μ)`. -/
theorem theorem_4_3_closed :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∃ n₀ : ℕ,
    ∀ (KH : ℕ → Type) [∀ j, Field (KH j)] [∀ j, DecidableEq (KH j)]
      (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j)),
    ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 liC (3 * e)) ≃ L)
        (eK : Bits (shR liC (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊cmsg * ((3 * e : ℕ) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExt liFam (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ cmsg * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        C.Dec = explicitDec eF Ext ∧
        (∀ μ, C.Enc μ =
          explicitEnc eF (paperSamp liFam (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)) μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  obtain ⟨c0, h0, n₀, h⟩ := theorem_4_3_closed_primes
  exact ⟨c0, h0, n₀, h LiPrimes.least⟩

end Closed

end Paper
