/-
# Theorems 2.8, 4.3 and Corollary C.31 with all their clauses, and Remark 4.5

The theorems of this file are stronger forms of those of `PaperTheorems.lean` and
`PaperTheoremsFlat.lean`, for every choice of the functions of the cited results (L1), (L1♭), (L2), and
thus in particular for the functions that the paper cites:

* `theorem_2_8_full`, `corollary_C_31_full`: (i), (ii) and (iii), where (iii) says that the sampler
  outputs a uniform pair of (ii);
* `theorem_4_3_full`, `theorem_4_3_b_full`: the decoder and the encoder are the algorithms of
  Definition 4.2; the constant is rational; `k` is bounded from both sides; `ε(q) ≤ 2^{4-k}` for
  `q ≤ 2^k`;
* `remark_4_5`: if (L1) holds for every prime of a set of allowed primes, with the same constants,
  then Theorem 4.3(a) holds for every allowed prime with the same `c_msg`, `n₀` and `ε(q)`, and also
  if the adversary chooses the prime, possibly at random, before the codeword is sampled.

As in the other files, the running times are not stated. In step 3 the sampler picks `y₄` uniformly
among the solutions of (C3); the paper does it with Gaussian elimination.
-/
import CnmcLean.PaperTheoremsFlat
import CnmcLean.Explicit.SamplerGen
import CnmcLean.Explicit.Algorithms
import CnmcLean.Remarks.CRS

open Finset Cnmc Cnmc.Explicit

namespace Cnmc

namespace Explicit

/-- The last clauses of Theorem 4.3, from the security of `Π[ℒ_𝔾 ∩ 𝒦, Ext]` and from a sampler for
`Ext`: Lemma C.23, and `ε(q) ≤ 2^{4-k}` for `q ≤ 2^k`. -/
lemma code_full {F : Type} [Field F] [DecidableEq F] [Fintype F] {e : ℕ} (he : 0 < e)
    {eF : Bits e ≃ F} (hF : XorAdd eF) {k : ℕ} (hk : 1 ≤ k)
    (Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k))
    (samp : Bits (19 * k + k) → PMF (Bits (3 * e) × Bits (3 * e)))
    (hsamp : (∃ x y : Bits (3 * e), ∀ _h : 0 < 19 * k + k,
        Ext x y ⟨19 * k + k - 1, by omega⟩ = true) →
      ∀ w, ∃ h, samp w = Paper.unif (onePre Ext w) h)
    (hne : ∀ m, ((explicitCode eF Ext).cls m).Nonempty)
    (hs : ((explicitCode eF Ext).code hne).IsCNM .superStrong
      (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ))))) :
    ∃ C : Paper.Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
      C.Dec = explicitDec eF Ext ∧
      (∀ μ, C.Enc μ = explicitEnc eF samp μ) ∧
      (∀ μ, ∃ (Γμ : Finset (Paper.Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
        (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = Paper.unif Γμ h) ∧
      C.IsCNM .superStrong
        (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) ∧
      ∀ q : ℕ, q ≤ 2 ^ k → C.IsSecure .superStrong q ((2 : ℝ) ^ (4 - (k : ℝ))) := by
  have := hF.charP
  have hdec : ∀ γ μ, ((explicitCode eF Ext).code hne).Dec γ = some μ ↔
      (∃ x y : SL2 F, γ = ![iota eF x, iota eF y, iota eF (x * y)]) ∧
        FirstOne (γ 0) ∧ FirstOne (γ 1) ∧ Ext (γ 0) (γ 1) = target μ := by
    intro γ μ
    change piDec _ _ γ = some μ ↔ _
    rw [piDec_eq, Finset.mem_inter, mem_table, Cnmc.box, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨hγ, hK⟩, hE⟩
      exact ⟨hγ, (mem_filter.1 (hK 0)).2, (mem_filter.1 (hK 1)).2, hE⟩
    · rintro ⟨⟨x, y, rfl⟩, h5, h6, hE⟩
      refine ⟨⟨⟨x, y, rfl⟩, fun i => ?_⟩, hE⟩
      fin_cases i
      · exact mem_filter.2 ⟨mem_univ _, h5⟩
      · exact mem_filter.2 ⟨mem_univ _, h6⟩
      · exact mem_image_of_mem _ (mem_univ _)
  have henc : ∀ μ, ∃ (Γμ : Finset (Paper.Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
      (∀ γ, γ ∈ Γμ ↔ ((explicitCode eF Ext).code hne).Dec γ = some μ) ∧
        ((explicitCode eF Ext).code hne).Enc μ = Paper.unif Γμ h :=
    fun μ => ⟨_, hne μ, fun γ => Decoder.mem_cls _, rfl⟩
  obtain ⟨hD, hE⟩ := code_algorithmic he hF Ext samp
    (fun μ => hsamp (lastOne_of_code hk Ext _ hdec henc) (target μ)) _ hdec henc
  exact ⟨_, hD, hE, henc, hs, fun q hq μ₀ μ₁ h A =>
    ((hs q μ₀ μ₁ h A).trans (min_le_right _ _)).trans (error_le hq)⟩

/-- `explicit_main` with a rational constant: `c_msg = c/(24·100·c_T·60)`, where the constant `c` of
Theorem 2.8 is rational and `cT` is a natural number. -/
theorem explicit_main_rat {cT : ℕ} {C cv αie Cie : ℝ} (hcT : 1 ≤ cT) (hT1 : TaoBSG.{0} cT)
    (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie) (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ cmsg : ℚ, 0 < cmsg ∧ ∀ d0 n0' : ℕ, ∃ n₀ : ℕ,
      ∀ (F1 : CBFam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' → ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 C (3 * e)) ≃ L)
        (eK : Bits (shR C (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      letI : Fintype F := Fintype.ofEquiv _ eF
      let k : ℕ := ⌊(cmsg : ℝ) * ((3 * e : ℕ) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExt F1 F2 (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ (cmsg : ℝ) * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧
      ∃ h : ∀ m, ((explicitCode eF Ext).cls m).Nonempty,
        ((explicitCode eF Ext).code h).IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  obtain ⟨c, hc0, hc4, hext⟩ := extractor_theorem hC hcv hai0 hai1 hCie
  have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hc4' : (c : ℝ) ≤ 1 / 4 := by
    have : ((c : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hc4
    simpa using this
  have hcT1 : (1 : ℝ) ≤ cT := by exact_mod_cast hcT
  have hcT0 : 0 < cT := hcT
  refine ⟨c / 24 / (100 * cT) / 60, by positivity, fun d0 n0' => ?_⟩
  obtain ⟨next, hnext⟩ := hext d0 n0'
  obtain ⟨cmsg, hcm⟩ : ∃ cmsg : ℚ, cmsg = c / 24 / (100 * cT) / 60 := ⟨_, rfl⟩
  have hcmsg : (cmsg : ℝ) = (c : ℝ) / 24 / (100 * (cT : ℝ)) / 60 := by rw [hcm]; push_cast; rfl
  rw [← hcm]
  refine ⟨max next (max 8 ⌈11 / (cmsg : ℝ)⌉₊),
    fun F1 F2 hdF hnF e he F _ _ eF hF L K _ _ eL eK hL hK => ?_⟩
  let _ : Fintype F := Fintype.ofEquiv _ eF
  have : CharP F 2 := hF.charP
  have h1 := le_of_max_le_left he
  have h2 := le_of_max_le_left (le_of_max_le_right he)
  have h3 := le_of_max_le_right (le_of_max_le_right he)
  obtain ⟨a1, a2, a3, a4⟩ := explicit_code hcT1 hT1 hc0' hc4' hcmsg (e := e) (by exact_mod_cast h2)
    ((Nat.le_ceil _).trans (by exact_mod_cast h3)) eF hF rfl
  obtain ⟨b1, -⟩ := hnext F1 F2 hdF hnF (3 * e) h1 _ a3 L K eL eK hL hK
  obtain ⟨h, hs⟩ := a4 _ b1
  exact ⟨by omega, a2, h, isCNM_min hs⟩

/-- `cTao = 2^1141` is a natural number. -/
lemma cTao_nat : ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) = cTao :=
  ⟨2 ^ 1141, Nat.one_le_two_pow, by unfold cTao; push_cast; rfl⟩

/-! ### (L1) with a prime as a parameter (Remark 4.5) -/

/-- (L1) as a family of functions given by a prime. For every input length `d`, `primes d` is the set
of the allowed primes (in the paper, the primes of the length that (L1) requires). For every allowed
`p`, the function `cb d p a ε` has the properties of (L1), with constants `C`, `cv` and a threshold
`d₀` that do not depend on `p`. -/
structure CBPrimeFam (C cv : ℝ) where
  d₀ : ℕ
  primes : ℕ → Set ℕ
  prime : ∀ d, ∀ p ∈ primes d, p.Prime
  nonempty : ∀ d, d₀ ≤ d → (primes d).Nonempty
  len : ℕ → ℕ → ℕ → ℝ → ℕ
  cb : ∀ (d p a : ℕ) (ε : ℝ), (Fin d → Bool) → (Fin d → Bool) → (Fin a → Bool) →
    (Fin (len d p a ε) → Bool)
  spec : ∀ d : ℕ, d₀ ≤ d → ∀ p ∈ primes d, ∀ (a : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
    C * (a + Real.logb 2 (1 / ε)) ≤ d → cv * d ≤ len d p a ε ∧ IsStrongCB (cb d p a ε) (0.9 * d) ε

namespace CBPrimeFam

variable {C cv : ℝ}

open scoped Classical in
/-- The prime that is used for the input length `d`: `p` itself if it is allowed for `d`, and some
allowed prime otherwise. -/
noncomputable def sel (F : CBPrimeFam C cv) (p d : ℕ) : ℕ :=
  if p ∈ F.primes d then p else if h : (F.primes d).Nonempty then h.some else 0

/-- An allowed prime is used as it is. -/
lemma sel_eq (F : CBPrimeFam C cv) {p d : ℕ} (hp : p ∈ F.primes d) : F.sel p d = p :=
  ite_eq_left hp

lemma sel_mem (F : CBPrimeFam C cv) (p : ℕ) {d : ℕ} (hd : F.d₀ ≤ d) : F.sel p d ∈ F.primes d := by
  unfold sel
  split_ifs with h1 h2
  · exact h1
  · exact h2.some_mem
  · exact absurd (F.nonempty d hd) h2

/-- **(L1) for the prime `p`.** The construction for states of `n` bits uses the correlation breaker
only for the input length `n₃ = shN3 n`. If `p` is allowed for this length, then the function used is
`cb n₃ p a ε`, by `sel_eq`. -/
noncomputable def forPrime (F : CBPrimeFam C cv) (p : ℕ) : CBFam C cv where
  d₀ := F.d₀
  len d a ε := F.len d (F.sel p d) a ε
  cb d a ε := F.cb d (F.sel p d) a ε
  spec d hd a ε h0 h1 h2 := F.spec d hd _ (F.sel_mem p hd) a ε h0 h1 h2

end CBPrimeFam

end Explicit

end Cnmc

namespace Paper

/-! ### Theorem 2.8 and Corollary C.31, with the sampler -/

/-- **Theorem 2.8**, (i), (ii) and (iii), for all functions `F1` of (L1) and `F2` of (L2). (i) and (ii)
are those of `theorem_2_8`. (iii) On input `z` the sampler `paperSamp` outputs a uniform pair of
`onePre Ext z`, i.e. of the set in (ii). The constant `c` depends only on the constants of (L1) and
(L2), and `n₀` depends on `F1`, `F2` only through bounds on `F1.d₀`, `F2.n₀`. -/
theorem theorem_2_8_full {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 / 4 ∧ ∀ d0 n0' : ℕ,
    ∃ n₀ : ℕ, ∀ (F1 : CBFam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' →
    ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, (l : ℝ) ≤ c * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (shN1 C n) ≃ L) (eK : Bits (shR C n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExt F1 F2 n eL eK l) ((1 - c) * n) ((2 : ℝ) ^ (-(c * n : ℝ))) ∧
      (∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
        FirstOne p.1 ∧ FirstOne p.2 ∧ paperExt F1 F2 n eL eK l p.1 p.2 = z).card * 2 ^ (l + 2) =
          2 ^ (2 * n)) ∧
      ∀ z : Bits l, ∃ h : (onePre (paperExt F1 F2 n eL eK l) z).Nonempty,
        paperSamp F1 F2 n eL eK l z = unif (onePre (paperExt F1 F2 n eL eK l) z) h := by
  obtain ⟨c, h0, h1, h⟩ := theorem_2_8_unif hC hcv hai0 hai1 hCie
  refine ⟨c, h0, h1, fun d0 n0' => ?_⟩
  obtain ⟨n₀, hn⟩ := h d0 n0'
  obtain ⟨n₁, hs⟩ := layout_sizes (C := C) (by linarith)
  obtain ⟨n₂, hb⟩ := ie_balanced (cv := cv) hcv hai0 hCie n0'
  refine ⟨max n₀ (max n₁ n₂), fun F1 F2 hdF hnF n hn01 l hl L K _ _ eL eK hL hK => ?_⟩
  obtain ⟨hnm, hbal⟩ := hn F1 F2 hdF hnF n (le_of_max_le_left hn01) l hl L K eL eK hL hK
  obtain ⟨hlay, hr, hr1⟩ := hs n (le_of_max_le_left (le_of_max_le_right hn01))
  exact ⟨hnm, hbal, fun z => blkSamp_paperIE_uniform F2 eL eK _
    (hb F2 hnF n (le_of_max_le_right (le_of_max_le_right hn01))) hlay (by omega) hr
    (oneBalanced_lastOne hbal) z⟩

/-- **Corollary C.31**, (i), (ii) and (iii), for all functions `F1` of (L1♭) and `F2` of (L2). (i) and
(ii) are those of `corollary_C_31`. (iii) On input `z` the sampler `paperSampFlat` outputs a uniform
pair of `onePre Ext♭ z`, i.e. of the set in (ii). The threshold `n₀` depends on `F1`, `F2` only
through bounds on `F1.d₀`, `F2.n₀`. -/
theorem corollary_C_31_full {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) (d0 n0' : ℕ) :
    ∃ n₀ : ℕ, ∀ (F1 : CB17Fam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' →
    ∀ n : ℕ, n₀ ≤ n → 0 < flC C n ∧ ∀ l : ℕ, (l : ℝ) ≤ flC C n * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (flN1 C n) ≃ L) (eK : Bits (flR C n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExtFlat F1 F2 n eL eK l) ((1 - flC C n) * n) ((2 : ℝ) ^ (-(flC C n * n))) ∧
      (∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
        FirstOne p.1 ∧ FirstOne p.2 ∧ paperExtFlat F1 F2 n eL eK l p.1 p.2 = z).card * 2 ^ (l + 2) =
          2 ^ (2 * n)) ∧
      ∀ z : Bits l, ∃ h : (onePre (paperExtFlat F1 F2 n eL eK l) z).Nonempty,
        paperSampFlat F1 F2 n eL eK l z = unif (onePre (paperExtFlat F1 F2 n eL eK l) z) h := by
  obtain ⟨n₀, hn⟩ := corollary_C_31_unif hC hcv hai0 hai1 hCie d0 n0'
  obtain ⟨n₁, hs⟩ := layout_sizes_flat (C := C) (by linarith)
  obtain ⟨n₂, hb⟩ := ie_balanced (cv := cv) hcv hai0 hCie n0'
  refine ⟨max n₀ (max n₁ n₂), fun F1 F2 hdF hnF n hn01 => ?_⟩
  obtain ⟨hc, hn⟩ := hn F1 F2 hdF hnF n (le_of_max_le_left hn01)
  refine ⟨hc, fun l hl L K _ _ eL eK hL hK => ?_⟩
  obtain ⟨hnm, hbal⟩ := hn l hl L K eL eK hL hK
  obtain ⟨hlay, hr, hr1⟩ := hs n (le_of_max_le_left (le_of_max_le_right hn01))
  exact ⟨hnm, hbal, fun z => blkSamp_paperIE_uniform F2 eL eK _
    (hb F2 hnF n (le_of_max_le_right (le_of_max_le_right hn01))) hlay (by omega) hr
    (oneBalanced_lastOne hbal) z⟩

/-! ### Theorem 4.3 -/

/-- **Theorem 4.3(a)** with all its clauses, except the running times, for all functions `F1` of (L1)
and `F2` of (L2). With `n = 3e ≥ n₀`, the field `F` with `2^e` elements, `k = ⌊c_msg n⌋` and the
extractor `Ext` of Theorem 2.8 with output length `20k`:
* the constant `c_msg` is rational, and `1 ≤ k` and `c_msg n/2 ≤ k ≤ c_msg n`;
* `Dec` is the algorithm `explicitDec`, and `Enc` is the algorithm `explicitEnc` with the sampler
  `paperSamp` of Theorem 2.8(iii) (Definition 4.2);
* `Enc(μ)` is a uniform element of `Γ_μ = Dec⁻¹(μ)` (Lemma C.23);
* the code is `ε`-continuously non-malleable against the super-strong oracle, with
  `ε(q) = min{1, 2^{1-k} + 10q·2^{-2k}}`, and `ε(q) ≤ 2^{4-k}` for every `q ≤ 2^k`.
The constant depends only on the constants of (L1) and (L2). The threshold `n₀` depends on `F1`, `F2`
only through bounds on `F1.d₀`, `F2.n₀`. -/
theorem theorem_4_3_full {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ cmsg : ℚ, 0 < cmsg ∧ ∀ d0 n0' : ℕ, ∃ n₀ : ℕ,
      ∀ (F1 : CBFam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' → ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 C (3 * e)) ≃ L)
        (eK : Bits (shR C (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊(cmsg : ℝ) * ((3 * e : ℕ) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExt F1 F2 (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ (cmsg : ℝ) * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧ (k : ℝ) ≤ cmsg * ((3 * e : ℕ) : ℝ) ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        C.Dec = explicitDec eF Ext ∧
        (∀ μ, C.Enc μ = explicitEnc eF (paperSamp F1 F2 (3 * e) eL eK (19 * k + k)) μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) ∧
        ∀ q : ℕ, q ≤ 2 ^ k → C.IsSecure .superStrong q ((2 : ℝ) ^ (4 - (k : ℝ))) := by
  obtain ⟨cN, hcN, hcT⟩ := cTao_nat
  obtain ⟨cmsg, h0, h⟩ := explicit_main_rat hcN (by rw [hcT]; exact taoBSG) hC hcv hai0 hai1 hCie
  refine ⟨cmsg, h0, fun d0 n0' => ?_⟩
  replace h0 : (0 : ℝ) ≤ cmsg := by exact_mod_cast h0.le
  obtain ⟨n₀, hn⟩ := h d0 n0'
  obtain ⟨n₁, hl⟩ := layout_sizes (C := C) (by linarith)
  obtain ⟨n₂, hb⟩ := ie_balanced (cv := cv) hcv hai0 hCie n0'
  refine ⟨max n₀ (max (max n₁ n₂) 1), fun F1 F2 hdF hnF e he F _ _ eF hF L K _ _ eL eK hL hK => ?_⟩
  have he1 := le_of_max_le_left (le_of_max_le_right he)
  have he2 : 1 ≤ 3 * e := le_of_max_le_right (le_of_max_le_right he)
  let _ : Fintype F := Fintype.ofEquiv _ eF
  obtain ⟨h1, h2, h3, h4⟩ := hn F1 F2 hdF hnF e (le_of_max_le_left he) F eF hF L K eL eK hL hK
  obtain ⟨hlay, hr, hr1⟩ := hl (3 * e) (le_of_max_le_left he1)
  exact ⟨h1, h2, Nat.floor_le (mul_nonneg h0 (Nat.cast_nonneg _)),
    code_full (by omega) hF h1 _ _ (fun hone => blkSamp_paperIE_uniform F2 eL eK _
      (hb F2 hnF (3 * e) (le_of_max_le_right he1)) hlay (by omega) hr hone) h3 h4⟩

/-- **Theorem 4.3(b)** with all its clauses, except the running times, for all functions `F1` of
(L1♭) and `F2` of (L2). The clauses are those of `theorem_4_3_full`, for the extractor `Ext♭` and its
sampler `paperSampFlat`, with `k = ⌊c♭_msg E⌋` and `E = ⌊σn/⌈log₂ n⌉⌋` (`flE`). -/
theorem theorem_4_3_b_full {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ cmsg : ℚ, 0 < cmsg ∧ ∀ d0 n0' : ℕ, ∃ n₀ : ℕ,
      ∀ (F1 : CB17Fam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' → ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (flN1 C (3 * e)) ≃ L)
        (eK : Bits (flR C (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊(cmsg : ℝ) * (flE C (3 * e) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExtFlat F1 F2 (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ (cmsg : ℝ) * (flE C (3 * e) : ℝ) / 2 ≤ k ∧ (k : ℝ) ≤ cmsg * (flE C (3 * e) : ℝ) ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        C.Dec = explicitDec eF Ext ∧
        (∀ μ, C.Enc μ = explicitEnc eF (paperSampFlat F1 F2 (3 * e) eL eK (19 * k + k)) μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) ∧
        ∀ q : ℕ, q ≤ 2 ^ k → C.IsSecure .superStrong q ((2 : ℝ) ^ (4 - (k : ℝ))) := by
  obtain ⟨cN, hcN, hcT⟩ := cTao_nat
  have hcN0 : 0 < cN := hcN
  obtain ⟨cmsg, hc⟩ : ∃ cmsg : ℚ, cmsg = 1 / (3600000 * (cN : ℚ)) := ⟨_, rfl⟩
  have hcm : (cmsg : ℝ) = 1 / (3600000 * cTao) := by rw [hc, ← hcT]; push_cast; rfl
  refine ⟨cmsg, by rw [hc]; positivity, fun d0 n0' => ?_⟩
  rw [hcm]
  have h0 : (0 : ℝ) ≤ 1 / (3600000 * cTao) := by have := one_le_cTao; positivity
  obtain ⟨n₀, hn⟩ := explicit_main_flat one_le_cTao taoBSG hC hcv hai0 hai1 hCie d0 n0'
  obtain ⟨n₁, hl⟩ := layout_sizes_flat (C := C) (by linarith)
  obtain ⟨n₂, hb⟩ := ie_balanced (cv := cv) hcv hai0 hCie n0'
  refine ⟨max n₀ (max (max n₁ n₂) 1), fun F1 F2 hdF hnF e he F _ _ eF hF L K _ _ eL eK hL hK => ?_⟩
  have he1 := le_of_max_le_left (le_of_max_le_right he)
  have he2 : 1 ≤ 3 * e := le_of_max_le_right (le_of_max_le_right he)
  let _ : Fintype F := Fintype.ofEquiv _ eF
  obtain ⟨h1, h2, -, h3, h4⟩ := hn F1 F2 hdF hnF e (le_of_max_le_left he) F eF hF L K eL eK hL hK
  obtain ⟨hlay, hr, hr1⟩ := hl (3 * e) (le_of_max_le_left he1)
  exact ⟨h1, h2, Nat.floor_le (mul_nonneg h0 (Nat.cast_nonneg _)),
    code_full (by omega) hF h1 _ _ (fun hone => blkSamp_paperIE_uniform F2 eL eK _
      (hb F2 hnF (3 * e) (le_of_max_le_right he1)) hlay (by omega) hr hone) h3 h4⟩

/-! ### Remark 4.5: every prime -/

/-- The code of Theorem 4.3(a) with the prime as a public string: `Gen` is the law `P` of the prime,
and for the prime `p` the encoder and the decoder are those of the code for the function
`(F1.forPrime p)` of (L1). -/
noncomputable def primeCode {C cv αie Cie : ℝ} (F1 : CBPrimeFam C cv) (F2 : IEFam αie Cie)
    {e k : ℕ} {F : Type} [Field F] [DecidableEq F] (eF : Bits e ≃ F) {L K : Type} [Field L] [Field K]
    (eL : Bits (shN1 C (3 * e)) ≃ L) (eK : Bits (shR C (3 * e)) ≃ K) (P : PMF ℕ) :
    CRSCode ℕ (fun _ : Fin 3 => Bits (3 * e)) (Bits k) where
  Gen := P
  Enc p := explicitEnc eF (paperSamp (F1.forPrime p) F2 (3 * e) eL eK (19 * k + k))
  Dec p := explicitDec eF (paperExt (F1.forPrime p) F2 (3 * e) eL eK (19 * k + k))

/-- **Remark 4.5**: Theorem 4.3(a) for every prime. Suppose that (L1) holds for every allowed prime,
with the same constants (`F1 : CBPrimeFam C cv`). Then, with the same rational `c_msg` and the same
`n₀` for all primes:
* for every prime `p` that is allowed for the input length `n₃ = shN3 n` of the correlation breaker,
  the code for `p` has all the properties of Theorem 4.3(a) (`theorem_4_3_full`), and in particular
  the same `ε(q)`;
* the adversary may choose the prime: for every law `P` on the allowed primes, the code whose public
  string is `p ← P` is correct and, for every `q`, `(q, ε(q))`-secure against adversaries that know
  `p`. (A fixed prime is the case in which `P` is concentrated on one point.) -/
theorem remark_4_5 {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ cmsg : ℚ, 0 < cmsg ∧ ∀ d0 n0' : ℕ, ∃ n₀ : ℕ,
      ∀ (F1 : CBPrimeFam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' → ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 C (3 * e)) ≃ L)
        (eK : Bits (shR C (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊(cmsg : ℝ) * ((3 * e : ℕ) : ℝ)⌋₊
      1 ≤ k ∧ (cmsg : ℝ) * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧ (k : ℝ) ≤ cmsg * ((3 * e : ℕ) : ℝ) ∧
      (∀ p ∈ F1.primes (shN3 (3 * e)),
        let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
          paperExt (F1.forPrime p) F2 (3 * e) eL eK (19 * k + k)
        ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
          C.Dec = explicitDec eF Ext ∧
          (∀ μ, C.Enc μ =
            explicitEnc eF (paperSamp (F1.forPrime p) F2 (3 * e) eL eK (19 * k + k)) μ) ∧
          (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
            (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
          C.IsCNM .superStrong
            (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) ∧
          ∀ q : ℕ, q ≤ 2 ^ k → C.IsSecure .superStrong q ((2 : ℝ) ^ (4 - (k : ℝ)))) ∧
      ∀ P : PMF ℕ, (∀ p ∈ P.support, p ∈ F1.primes (shN3 (3 * e))) →
        (primeCode (k := k) F1 F2 eF eL eK P).IsCorrect 0 ∧
        ∀ q : ℕ, (primeCode (k := k) F1 F2 eF eL eK P).IsSecure .superStrong q
          (min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3_full hC hcv hai0 hai1 hCie
  refine ⟨cmsg, h0, fun d0 n0' => ?_⟩
  obtain ⟨n₀, hn⟩ := h d0 n0'
  refine ⟨n₀, fun F1 F2 hdF hnF e he F _ _ eF hF L K _ _ eL eK hL hK => ?_⟩
  have key := fun p : ℕ => hn (F1.forPrime p) F2 hdF hnF e he F eF hF L K eL eK hL hK
  obtain ⟨h1, h2, h3, -⟩ := key 0
  refine ⟨h1, h2, h3, fun p _ => (key p).2.2.2, fun P hP => ?_⟩
  have hgood : (1 : ℝ) - 0 ≤ (P.toOuterMeasure P.support).toReal := by
    rw [(PMF.toOuterMeasure_apply_eq_one_iff P _).2 subset_rfl]; simp
  refine ⟨(primeCode F1 F2 eF eL eK P).isCorrect_of_good P.support hgood fun p _ => ?_, fun q => ?_⟩
  · obtain ⟨D, hD, hE, -⟩ := (key p).2.2.2
    exact ⟨D, funext hE, hD⟩
  · rw [← zero_add (min 1 _)]
    refine (primeCode F1 F2 eF eL eK P).isSecure_of_good .superStrong P.support (by positivity)
      hgood fun p _ => ?_
    obtain ⟨D, hD, hE, -, hs, -⟩ := (key p).2.2.2
    exact ⟨D, funext hE, hD, hs q⟩

end Paper
