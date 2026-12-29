/-
# The theorems of the paper, stated with the definitions of Section 2

Every theorem of this file has the number of the paper, and its proof is one line that refers to the
file with the actual proof. The definitions of Section 2 (`Paper.Code`, `Paper.oracle`,
`Paper.Tamper`, `Paper.Code.IsSecure`, `Paper.Code.IsCNM`, `Paper.IsNMExt`, `Paper.CRSCode`, …) are in
`Section2.lean`. The other definitions that occur in the statements are:

* Theorems 2.8 and 4.3: the cited results `CBFam` (L1) and `IEFam` (L2), the extractor
  `paperExt` (Definition C.27) with its block lengths, `XorAdd` (field elements as strings), `iota`
  (group elements as strings), `FirstOne` (the string begins with `1`), `target μ = 0^{19k} ‖ μ`;
* Theorem 5.2: `ThreeState.validSet`, `ThreeState.dec`, `ThreeState.prob`;
* Appendix B.2: `Code.Valid`, `Code.IsWitness`, `Code.ambFor`, `nbits`, `Algorithm.AliveBeforeLast`;
* Proposition A.3: `Simulator`, `withSimulator`, `withOracle`.

Of the three results that the paper cites for case (a) of Theorem 4.3, (T1) and (L2) are proved in
`Explicit/TaoBSG.lean` (`taoBSG`) and `Explicit/SeededExt.lean` (`seededExtractor`). The only
hypothesis that is left is (L1), the correlation breaker of [Li23, Lemma 5.1]. Theorems 2.8 and 4.3
hold for every choice of the functions `F2` of (L2), in particular for the concrete functions
`hashFam` of `Explicit/SeededExt.lean`. `theorem_2_8_exists` and `theorem_4_3_exists` say only that an
extractor and a code exist. The statement on the explicit code is `theorem_4_3`, which describes the
code.

(L1) is proved too, for a concrete function: `Prob.Li51.liFam` (`Pseudorandom/Li51/`). The theorems
of this file are applied to it in `Pseudorandom/Li51/PaperLi.lean`; `theorem_4_3_closed` there is
`theorem_4_3` for `liFam` and `hashFam`, with no cited hypothesis.

The main theorems of the paper are stated in four files: this one, `PaperTheoremsFlat.lean` (case (b)
of Theorem 4.3 and Corollary C.31 from the hypothesis (L1♭)), `Pseudorandom/Li51/PaperLi.lean`
(case (a) and Theorem 2.8 with no hypothesis) and `Pseudorandom/Li17/PaperFlat.lean` (case (b) and
Corollary C.31 with no hypothesis).

What Lean does not state: the running times (Theorem 2.8(iii), those of Lemma C.23, and the word "explicit" in
Theorem 4.3).
-/
import CnmcLean.Explicit.Explicit43
import CnmcLean.Explicit.TaoBSG
import CnmcLean.Explicit.SeededExt
import CnmcLean.ThreeState.Main
import CnmcLean.Lower.Results
import CnmcLean.Simulation

open Finset Cnmc Cnmc.Explicit

namespace Paper

/-! ### Theorem 2.8: the extractor -/

/-- **Theorem 2.8 with a uniform threshold**: as `theorem_2_8`, where `n₀` depends on the functions
`F1`, `F2` of (L1), (L2) only through bounds `d0`, `n0'` on their thresholds `F1.d₀`, `F2.n₀`. -/
theorem theorem_2_8_unif {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 / 4 ∧ ∀ d0 n0' : ℕ,
    ∃ n₀ : ℕ, ∀ (F1 : CBFam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' →
    ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, (l : ℝ) ≤ c * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (shN1 C n) ≃ L) (eK : Bits (shR C n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExt F1 F2 n eL eK l) ((1 - c) * n) ((2 : ℝ) ^ (-(c * n : ℝ))) ∧
      ∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
        FirstOne p.1 ∧ FirstOne p.2 ∧ paperExt F1 F2 n eL eK l p.1 p.2 = z).card * 2 ^ (l + 2) =
          2 ^ (2 * n) := by
  obtain ⟨c, h0, h1, h⟩ := extractor_theorem hC hcv hai0 hai1 hCie
  refine ⟨c, h0, h1, fun d0 n0' => ?_⟩
  obtain ⟨n₀, h⟩ := h d0 n0'
  refine ⟨n₀, fun F1 F2 hdF hnF n hn l hl L K _ _ eL eK hL hK => ?_⟩
  obtain ⟨h2, h3⟩ := h F1 F2 hdF hnF n hn l hl L K eL eK hL hK
  exact ⟨(isNMExt_iff_paper _ _ _).1 h2, h3⟩

/-- **Theorem 2.8**, (i) and (ii). `F1` and `F2` are the functions of the cited results (L1) and (L2).
For all large `n` and every `ℓ ≤ c n`, the function `Ext` of Definition C.27 is a
`((1-c)n, 2^{-cn})`-non-malleable extractor, and for every `z` exactly `2^{2n-ℓ-2}` pairs `(x, y)`
satisfy `Ext(x, y) = z` and have the property that both `x` and `y` begin with `1`. The constant `c`
depends only on the constants of (L1) and (L2). -/
theorem theorem_2_8 {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 / 4 ∧ ∀ (F1 : CBFam C cv) (F2 : IEFam αie Cie),
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, (l : ℝ) ≤ c * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (shN1 C n) ≃ L) (eK : Bits (shR C n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExt F1 F2 n eL eK l) ((1 - c) * n) ((2 : ℝ) ^ (-(c * n : ℝ))) ∧
      ∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
        FirstOne p.1 ∧ FirstOne p.2 ∧ paperExt F1 F2 n eL eK l p.1 p.2 = z).card * 2 ^ (l + 2) =
          2 ^ (2 * n) := by
  obtain ⟨c, h0, h1, h⟩ := theorem_2_8_unif hC hcv hai0 hai1 hCie
  exact ⟨c, h0, h1, fun F1 F2 => ⟨_, (h F1.d₀ F2.n₀).choose_spec F1 F2 le_rfl le_rfl⟩⟩

/-- The existence part of Theorem 2.8, stated only with the definitions of Section 2 and with (L1) as
the only hypothesis: (L2) is `seededExtractor`. -/
theorem theorem_2_8_exists {C cv : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hL1 : CorrelationBreaker C cv) :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 / 4 ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ l : ℕ, (l : ℝ) ≤ c * n →
      ∃ Ext : Bits n → Bits n → Bits l,
        IsNMExt Ext ((1 - c) * n) ((2 : ℝ) ^ (-(c * n : ℝ))) ∧
        ∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
          FirstOne p.1 ∧ FirstOne p.2 ∧ Ext p.1 p.2 = z).card * 2 ^ (l + 2) = 2 ^ (2 * n) := by
  obtain ⟨F1⟩ := hL1.fam
  obtain ⟨F2⟩ := seededExtractor.fam
  obtain ⟨c, h0, h1, h⟩ := theorem_2_8 hC hcv (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
    (by norm_num : (0 : ℝ) < 12)
  obtain ⟨n₀, h⟩ := h F1 F2
  obtain ⟨n₁, hs⟩ := layout_sizes (C := C) (by linarith)
  refine ⟨c, h0, h1, max n₀ n₁, fun n hn l hl => ?_⟩
  obtain ⟨-, hr, hr1⟩ := hs n (le_of_max_le_right hn)
  obtain ⟨L, _, eL, hL⟩ := encodings_exist (a := shN1 C n) (by omega)
  obtain ⟨K, _, eK, hK⟩ := encodings_exist (a := shR C n) (by omega)
  exact ⟨_, h n (le_of_max_le_left hn) l hl L K eL eK hL hK⟩

/-! ### Theorem 4.3: the explicit code -/

/-- **Theorem 4.3 with a uniform threshold**: as `theorem_4_3`, where `n₀` depends on the functions
`F1`, `F2` of (L1), (L2) only through bounds `d0`, `n0'` on their thresholds `F1.d₀`, `F2.n₀`. -/
theorem theorem_4_3_unif {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie) (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∀ d0 n0' : ℕ, ∃ n₀ : ℕ,
      ∀ (F1 : CBFam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' → ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 C (3 * e)) ≃ L)
        (eK : Bits (shR C (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊cmsg * ((3 * e : ℕ) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExt F1 F2 (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ cmsg * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        (∀ γ μ, C.Dec γ = some μ ↔
          (∃ x y : SL2 F, γ = ![iota eF x, iota eF y, iota eF (x * y)]) ∧
            FirstOne (γ 0) ∧ FirstOne (γ 1) ∧ Ext (γ 0) (γ 1) = target μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  obtain ⟨cmsg, h0, h⟩ := explicit_main one_le_cTao taoBSG hC hcv hai0 hai1 hCie
  refine ⟨cmsg, h0, fun d0 n0' => ?_⟩
  obtain ⟨n₀, h⟩ := h d0 n0'
  refine ⟨n₀, fun F1 F2 hdF hnF e he F _ _ eF hF L K _ _ eL eK hL hK => ?_⟩
  letI : Fintype F := Fintype.ofEquiv _ eF
  obtain ⟨h1, h2, -, h3, h4⟩ := h F1 F2 hdF hnF e he F eF hF L K eL eK hL hK
  refine ⟨h1, h2, _, fun γ μ => ?_, fun μ => ⟨_, h3 μ, fun γ => Decoder.mem_cls _, rfl⟩, h4⟩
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

/-- **Theorem 4.3**, without the running times. Let `F` be a field whose elements are the strings of
`e ≥ n₀/3` bits, let `n = 3e` be the length of a state, let `𝔾 = SL₂(F)`, let `k = ⌊c_msg n⌋`, and
let `Ext` be the extractor of Theorem 2.8 with output length `20k` (written `19k + k`). There is a
code `C` with messages of `k` bits such that:
* `Dec(γ) = μ` if and only if `γ ∈ ℒ_𝔾`, i.e. `γ = (ι(x), ι(y), ι(xy))` for some `x, y ∈ 𝔾`, the
  first two states begin with `1`, and `Ext(γ₁, γ₂) = 0^{19k} ‖ μ`; hence `C = Π[ℒ_𝔾 ∩ 𝒦, Ext]`;
* `Enc(μ)` is a uniformly random element of `Γ_μ = Dec⁻¹(μ)`;
* `C` is `ε`-continuously non-malleable against the super-strong oracle, with
  `ε(q) = min{1, 2^{1-k} + 10q·2^{-2k}}`.
Moreover `k ≥ 1` and `k ≥ c_msg n/2`. `F1` and `F2` are the functions of the cited results (L1) and
(L2). Tao's theorem (T1) is proved in `Explicit/TaoBSG.lean`, so it is not a hypothesis. -/
theorem theorem_4_3 {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie) (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∀ (F1 : CBFam C cv) (F2 : IEFam αie Cie), ∃ n₀ : ℕ, ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 C (3 * e)) ≃ L)
        (eK : Bits (shR C (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊cmsg * ((3 * e : ℕ) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExt F1 F2 (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ cmsg * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        (∀ γ μ, C.Dec γ = some μ ↔
          (∃ x y : SL2 F, γ = ![iota eF x, iota eF y, iota eF (x * y)]) ∧
            FirstOne (γ 0) ∧ FirstOne (γ 1) ∧ Ext (γ 0) (γ 1) = target μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3_unif hC hcv hai0 hai1 hCie
  exact ⟨cmsg, h0, fun F1 F2 => ⟨_, (h F1.d₀ F2.n₀).choose_spec F1 F2 le_rfl le_rfl⟩⟩

/-- The existence part of Theorem 4.3, stated only with the definitions of Section 2 and with the
cited result (L1), in the form in which it is quoted in the paper, as the only hypothesis: `ε(q) ≤ 2^{4-k}` for every
`q ≤ 2^k`. -/
theorem theorem_4_3_exists {C cv : ℝ} (hC : 1 < C) (hcv : 0 < cv)
    (hL1 : CorrelationBreaker C cv) :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 3 ∣ n → n₀ ≤ n →
      ∃ (k : ℕ) (C : Code (fun _ : Fin 3 => Bits n) (Bits k)),
        k = ⌊cmsg * (n : ℝ)⌋₊ ∧ cmsg * n / 2 ≤ k ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) ∧
        ∀ q : ℕ, q ≤ 2 ^ k → C.IsSecure .superStrong q ((2 : ℝ) ^ (4 - (k : ℝ))) := by
  obtain ⟨F1⟩ := hL1.fam
  obtain ⟨F2⟩ := seededExtractor.fam
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3 hC hcv
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) (by norm_num : (0 : ℝ) < 12)
  obtain ⟨n₀, h⟩ := h F1 F2
  obtain ⟨n₁, hs⟩ := layout_sizes (C := C) (by linarith)
  refine ⟨cmsg, h0, max (max n₀ n₁) 3, fun n h3 hn => ?_⟩
  obtain ⟨e, rfl⟩ := h3
  have hn0 := le_of_max_le_left (le_of_max_le_left hn)
  have hn3 := le_of_max_le_right hn
  obtain ⟨-, hr, hr1⟩ := hs (3 * e) (le_of_max_le_right (le_of_max_le_left hn))
  obtain ⟨F, _, eF, hF⟩ := encodings_exist (a := e) (by omega)
  obtain ⟨L, _, eL, hL⟩ := encodings_exist (a := shN1 C (3 * e)) (by omega)
  obtain ⟨K, _, eK, hK⟩ := encodings_exist (a := shR C (3 * e)) (by omega)
  classical
  obtain ⟨-, h2, code, -, -, hcnm⟩ := h e hn0 F eF hF L K eL eK hL hK
  refine ⟨_, code, rfl, h2, hcnm, fun q hq μ₀ μ₁ hne A => ?_⟩
  exact ((hcnm q μ₀ μ₁ hne A).trans (min_le_right _ _)).trans (error_le hq)

/-! ### Theorem 5.2: the random code -/

/-- **Theorem 5.2** (`Cnmc.ThreeState.main3`, with the event written out). For every `n ∈ 128ℕ`
with `n ≥ 1536`, let `m = 2^n`, and sample `Pres ⊆ Σ³` and `lab : Σ³ → {0,1}^{n/128}` as in
Construction 5.1, with `p = m^{-9/8}`. With probability at least `1 - 2m^{-1/64}`, every `Γ_μ` is
nonempty, and the code with decoder `dec Pres lab`, whose encoder outputs a uniform element of
`Γ_μ`, is `ε`-continuously non-malleable against the super-strong oracle, with
`ε(q) = min{1, 2m^{-5/384} + 6q·m^{-3/128}}`. -/
theorem theorem_5_2 (n : ℕ) (hn : 128 ∣ n) (hn' : 1536 ≤ n) :
    1 - 2 * ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 64 : ℝ)) ≤
      ThreeState.prob (Q := Bits n) (M := Bits (n / 128)) (((2 ^ n : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)))
        fun Pres lab => ∃ C : Code (fun _ : Fin 3 => Bits n) (Bits (n / 128)),
          C.Dec = ThreeState.dec Pres lab ∧
          (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits n)) (h : Γμ.Nonempty),
            (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
          C.IsCNM .superStrong (fun q => min 1 (2 * ((2 ^ n : ℕ) : ℝ) ^ (-(5 / 384 : ℝ)) +
            6 * (q : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ (-(3 / 128 : ℝ)))) := by
  have h1 : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine (ThreeState.main3 n hn hn').trans (ThreeState.prob_mono (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)) fun Pres lab h => ?_)
  obtain ⟨h2, h3⟩ := h
  exact ⟨_, rfl, fun μ => ⟨_, h2 μ, fun γ => Decoder.mem_cls _, rfl⟩, h3⟩

/-! ### Appendix B.2: lower bounds -/

section Lower

variable {t : ℕ} {Sg : Fin t → Type} {M : Type} [∀ j, Fintype (Sg j)]

/-- **Theorem B.2** (`t`-state attack). Let `𝒜' = C.ambFor kind`, i.e. `𝒜' = 𝒜` for the
super-strong oracle and `𝒜' = 𝒜^msg` for the strong and for the weak one. For every `j ∈ 𝒜'` fix a
witness `w j`, with two different messages for the strong and for the weak oracle. Let `μ₀ ≠ μ₁`.
For the weak oracle, assume moreover that `{μ₀, μ₁} ≠ 𝒲_j` for every `j ∈ 𝒜'`. If `|𝒜'| ≥ t - 2`,
then there is a (deterministic) adversary that makes at most `1 + ∑_{j ∈ 𝒜'} n_j` queries and has
advantage `1` for the pair `μ₀, μ₁`, and the oracle never self-destructs before its last query. -/
theorem theorem_B_2 (C : Code Sg M) (kind : Kind) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁)
    (w : Fin t → Word Sg × Word Sg)
    (hw : ∀ j ∈ C.ambFor kind, C.IsWitness j (w j).1 (w j).2)
    (hmsg : kind ≠ .superStrong → ∀ j ∈ C.ambFor kind, C.Dec (w j).1 ≠ C.Dec (w j).2)
    (hweak : kind = .weak → ∀ j ∈ C.ambFor kind,
      ({some μ₀, some μ₁} : Set (Option M)) ≠ {C.Dec (w j).1, C.Dec (w j).2})
    (hA : t ≤ (C.ambFor kind).card + 2) :
    ∃ a : Algorithm (Tampering Sg) (Answer Sg M) Bool (1 + ∑ j ∈ C.ambFor kind, nbits Sg j),
      C.advantage kind (fun _ _ => PMF.pure a) μ₀ μ₁ = 1 ∧
        ∀ γ, C.Dec γ = some μ₀ ∨ C.Dec γ = some μ₁ →
          a.AliveBeforeLast (oracle kind C.Dec μ₀ μ₁ γ) .alive :=
  attack_theorem C kind hne w hw hmsg hweak hA

/-- **Corollary B.3**: if a code is `(1 + ∑_j n_j, ε)`-secure with `ε < 1` against the super-strong
(resp. the strong) oracle, then `|𝒜| ≤ t - 3` (resp. `|𝒜^msg| ≤ t - 3`). -/
theorem corollary_B_3 [Nontrivial M] (C : Code Sg M) {kind : Kind} (hk : kind ≠ .weak) {ε : ℝ}
    (hε : ε < 1) (hsec : C.IsSecure kind (1 + ∑ j, nbits Sg j) ε) :
    (C.ambFor kind).card + 3 ≤ t :=
  count C hk hε hsec

/-- **Corollary B.3(i)**: for `t ≤ 2` no such code exists, for either oracle. -/
theorem corollary_B_3_i [Nontrivial M] (ht : t ≤ 2) (C : Code Sg M) {kind : Kind}
    (hk : kind ≠ .weak) {ε : ℝ} (hε : ε < 1) : ¬ C.IsSecure kind (1 + ∑ j, nbits Sg j) ε :=
  count_two ht C hk hε

/-- **Corollary B.3(ii)**: for `t = 3` and the super-strong oracle, any two states of a valid
codeword determine the third, and `|Γ| ≤ |Σ_i| |Σ_j|` for all `i ≠ j`. -/
theorem corollary_B_3_ii {Sg : Fin 3 → Type} [∀ j, Fintype (Sg j)] [Nontrivial M]
    (C : Code Sg M) {ε : ℝ} (hε : ε < 1)
    (hsec : C.IsSecure .superStrong (1 + ∑ j, nbits Sg j) ε) :
    (∀ i j : Fin 3, i ≠ j → ∀ γ γ', C.Valid γ → C.Valid γ' → γ i = γ' i → γ j = γ' j → γ = γ') ∧
      ∀ i j : Fin 3, i ≠ j →
        Nat.card {γ // C.Valid γ} ≤ Fintype.card (Sg i) * Fintype.card (Sg j) := by
  classical
  obtain ⟨h1, h2⟩ := count_latin C hε hsec
  refine ⟨h1, fun i j hij => le_trans (le_of_eq ?_) (h2 i j hij)⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Corollary B.3(iii)**: for `t = 3` and the strong oracle, any two states of a valid codeword
determine its message. -/
theorem corollary_B_3_iii {Sg : Fin 3 → Type} [∀ j, Fintype (Sg j)] [Nontrivial M] (C : Code Sg M)
    {ε : ℝ} (hε : ε < 1) (hsec : C.IsSecure .strong (1 + ∑ j, nbits Sg j) ε) :
    ∀ i j : Fin 3, i ≠ j → ∀ γ γ', C.Valid γ → C.Valid γ' → γ i = γ' i → γ j = γ' j →
      C.Dec γ = C.Dec γ' :=
  count_message C hε hsec

omit [∀ j, Fintype (Sg j)] in
/-- **Remark 2.4**: super-strong security implies strong security, which implies weak security. -/
theorem remark_2_4 (C : Code Sg M) (q : ℕ) (ε : ℝ) :
    (C.IsSecure .superStrong q ε → C.IsSecure .strong q ε) ∧
      (C.IsSecure .strong q ε → C.IsSecure .weak q ε) :=
  ⟨fun h => h.strong, fun h => h.weak⟩

/-- **Corollary B.4(i)**: for every `n ∈ 128ℕ` with `n ≥ 1536` there is a 3-split-state code with
states of `n` bits and messages of `n/128` bits that is `ε`-continuously non-malleable against the
super-strong and against the strong oracle, with `ε(q) = min{1, 2·2^{-5n/384} + 6q·2^{-3n/128}}`. -/
theorem corollary_B_4_i (n : ℕ) (hn : 128 ∣ n) (hn' : 1536 ≤ n) :
    ∃ C : Code (fun _ : Fin 3 => Bits n) (Bits (n / 128)), ∀ kind : Kind, kind ≠ .weak →
      C.IsCNM kind (fun q => min 1 (2 * (2 : ℝ) ^ (-(5 * n / 384 : ℝ)) +
        6 * (q : ℝ) * (2 : ℝ) ^ (-(3 * n / 128 : ℝ)))) := by
  obtain ⟨C, hC⟩ := ThreeState.exists_code_cnm n hn hn'
  have e : ∀ x : ℝ, ((2 ^ n : ℕ) : ℝ) ^ (-x) = (2 : ℝ) ^ (-(x * n)) := by
    intro x
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have h : C.IsCNM .superStrong (fun q => min 1 (2 * (2 : ℝ) ^ (-(5 * n / 384 : ℝ)) +
      6 * (q : ℝ) * (2 : ℝ) ^ (-(3 * n / 128 : ℝ)))) := by
    intro q
    have := hC q
    simp only [e] at this
    convert this using 6 <;> ring
  refine ⟨C, fun kind hk => ?_⟩
  cases kind
  · exact h
  · exact fun q => (h q).strong
  · exact absurd rfl hk

/-- **Corollary B.4(ii)**: for `t ≤ 2`, for every `t`-split-state code and for every pair `μ₀ ≠ μ₁`,
there is an adversary that makes at most `1 + ∑_j n_j` queries to the super-strong (or to the
strong) oracle and has advantage `1` for this pair. -/
theorem corollary_B_4_ii (ht : t ≤ 2) (C : Code Sg M) {kind : Kind} (hk : kind ≠ .weak)
    {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁) :
    ∃ A : Adversary Sg M (1 + ∑ j, nbits Sg j),
      C.advantage kind A μ₀ μ₁ = 1 :=
  two_states_attack ht C hk hne

/-- **Corollary B.4(ii)**, last sentence: if the states have `n` bits, then `tn + 1` queries are
enough. -/
theorem corollary_B_4_ii_bits {n : ℕ} (ht : t ≤ 2) (C : Code (fun _ : Fin t => Bits n) M)
    {kind : Kind} (hk : kind ≠ .weak) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁) :
    ∃ A : Adversary (fun _ : Fin t => Bits n) M (t * n + 1),
      C.advantage kind A μ₀ μ₁ = 1 :=
  sum_nbits_bits t n ▸ two_states_attack ht C hk hne

/-- **Proposition B.5**: let `t ≤ 2`, and consider a `(1-ν)`-correct `t`-split-state code in the CRS
model. For every pair `μ₀ ≠ μ₁` there is an adversary that makes at most `1 + ∑_j n_j` queries to
the super-strong (or to the strong) oracle, and has advantage at least `1 - ν` for this pair. -/
theorem proposition_B_5 {Crs : Type} (ht : t ≤ 2) (C : CRSCode Crs Sg M) {ν : ℝ}
    (hC : C.IsCorrect ν) {kind : Kind} (hk : kind ≠ .weak) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁) :
    ∃ A : Crs → Adversary Sg M (1 + ∑ j, nbits Sg j),
      1 - ν ≤ C.advantage kind A μ₀ μ₁ :=
  two_states_crs ht C hC hk hne

omit [∀ j, Fintype (Sg j)] in
/-- **Proposition B.6**: if there are two messages and every point is a valid codeword, then the code
is `(q, 0)`-secure against the weak oracle for every `q`. -/
theorem proposition_B_6 (hM : Nat.card M = 2) (C : Code Sg M) (hΓ : ∀ γ, C.Valid γ) (q : ℕ) :
    C.IsSecure .weak q 0 :=
  two_messages hM C hΓ q

/-- **Proposition B.6**, the example: the code with two states of `n ≥ 1` bits,
`Dec(x, y) = ⟨x, y⟩` and `Enc(μ)` uniform on `Dec⁻¹(μ)`. -/
theorem proposition_B_6_example (n : ℕ) (hn : 1 ≤ n) (q : ℕ) :
    (innerProductCode n hn).IsSecure .weak q 0 :=
  innerProductCode_weak n hn q

/-- **Corollary B.7**: let `binom(|M|, 2) > t`. If a code is `(1 + ∑_j n_j, ε)`-secure against the weak
oracle with `ε < 1`, then `|𝒜^msg| ≤ t - 3`. -/
theorem corollary_B_7 [Fintype M] (hM : t < (Fintype.card M).choose 2) (C : Code Sg M) {ε : ℝ}
    (hε : ε < 1) (hsec : C.IsSecure .weak (1 + ∑ j, nbits Sg j) ε) : C.ambMsg.card + 3 ≤ t :=
  count_weak hM C hε hsec

/-- **Corollary B.7(i)**: for every code with one or two states and at least three messages, there is
an adversary with at most `1 + ∑_j n_j` queries to the weak oracle and advantage `1` for some pair
`μ₀ ≠ μ₁`. -/
theorem corollary_B_7_i [Fintype M] (ht : t ≤ 2) (hM : 3 ≤ Fintype.card M) (C : Code Sg M) :
    ∃ μ₀ μ₁ : M, μ₀ ≠ μ₁ ∧ ∃ A : Adversary Sg M (1 + ∑ j, nbits Sg j),
      C.advantage .weak A μ₀ μ₁ = 1 :=
  weak_two_states ht hM C

/-- **Corollary B.7(ii)**: for `t = 3` and `|M| ≥ 4`, any two states of a valid codeword determine its
message. -/
theorem corollary_B_7_ii {Sg : Fin 3 → Type} [∀ j, Fintype (Sg j)] [Fintype M]
    (hM : 4 ≤ Fintype.card M) (C : Code Sg M) {ε : ℝ} (hε : ε < 1)
    (hsec : C.IsSecure .weak (1 + ∑ j, nbits Sg j) ε) :
    ∀ i j : Fin 3, i ≠ j → ∀ γ γ', C.Valid γ → C.Valid γ' → γ i = γ' i → γ j = γ' j →
      C.Dec γ = C.Dec γ' :=
  weak_three_states hM C hε hsec

end Lower

/-! ### Proposition A.3: simulation-based security -/

section Simulation

variable {t : ℕ} {Sg : Fin t → Type} {M : Type}

/-- **Proposition A.3(i)**: fix the super-strong or the strong oracle. If the code is `(q, ε)`-secure,
then there is a simulator `S` such that, for every adversary `A` with at most `q` queries and for
every `μ`, we have `SD(A^{O_{Enc(μ)}}; A^S) ≤ ε`. -/
theorem proposition_A_3_i [Nonempty M] {kind : Kind} (hk : kind ≠ .weak) (C : Code Sg M) {q : ℕ}
    {ε : ℝ} (hε : 0 ≤ ε) (hsec : C.IsSecure kind q ε) :
    ∃ S : Simulator (Tampering Sg) (Answer Sg M), ∀
      (A : PMF (Algorithm (Tampering Sg) (Answer Sg M) Bool q)) (μ : M),
      SD (withOracle kind C A μ) (withSimulator A S) ≤ ε :=
  simulation_of_game hk C hε hsec

/-- **Proposition A.3(ii)**: conversely, suppose that for every adversary `A` with at most `q` queries
there is a simulator `S_A` with `SD(A^{O_{Enc(μ)}}; A^{S_A}) ≤ ε` for every `μ`. Then, the code is
`(q, 2ε)`-secure. -/
theorem proposition_A_3_ii {kind : Kind} (hk : kind ≠ .weak) (C : Code Sg M) {q : ℕ} {ε : ℝ}
    (h : ∀ A : PMF (Algorithm (Tampering Sg) (Answer Sg M) Bool q),
      ∃ S : Simulator (Tampering Sg) (Answer Sg M),
        ∀ μ : M, SD (withOracle kind C A μ) (withSimulator A S) ≤ ε) :
    C.IsSecure kind q (2 * ε) :=
  game_of_simulation hk C h

end Simulation

end Paper
