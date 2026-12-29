/-
# Case (b) of Theorem 4.3 and Corollary C.31, stated with the definitions of Section 2

The prime-free variant: the correlation breaker is (L1♭) = [Li17, Lemma 5.3] (`CB17Fam`), a
hypothesis, and the extractor is `paperExtFlat` (Definition C.29). (T1) is proved (`taoBSG`), and
(L2) is any `IEFam`, for instance `hashFam`. The proofs are in `Explicit/PrimeFree/`.
-/
import CnmcLean.PaperTheorems
import CnmcLean.Explicit.PrimeFree.Main

open Finset Cnmc Cnmc.Explicit

namespace Paper

/-- **Corollary C.31 with a uniform threshold**: as `corollary_C_31`, where `n₀` depends on the
functions `F1`, `F2` of (L1♭), (L2) only through bounds `d0`, `n0'` on their thresholds. -/
theorem corollary_C_31_unif {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) (d0 n0' : ℕ) :
    ∃ n₀ : ℕ, ∀ (F1 : CB17Fam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' →
    ∀ n : ℕ, n₀ ≤ n → 0 < flC C n ∧ ∀ l : ℕ, (l : ℝ) ≤ flC C n * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (flN1 C n) ≃ L) (eK : Bits (flR C n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExtFlat F1 F2 n eL eK l) ((1 - flC C n) * n) ((2 : ℝ) ^ (-(flC C n * n))) ∧
      ∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
        FirstOne p.1 ∧ FirstOne p.2 ∧ paperExtFlat F1 F2 n eL eK l p.1 p.2 = z).card * 2 ^ (l + 2) =
          2 ^ (2 * n) := by
  obtain ⟨n₀, h⟩ := extractor_theorem_flat hC hcv hai0 hai1 hCie d0 n0'
  refine ⟨n₀, fun F1 F2 hdF hnF n hn =>
    ⟨(h F1 F2 hdF hnF n hn).1, fun l hl L K _ _ eL eK hL hK => ?_⟩⟩
  obtain ⟨h2, h3⟩ := (h F1 F2 hdF hnF n hn).2 l hl L K eL eK hL hK
  exact ⟨(isNMExt_iff_paper _ _ _).1 h2, h3⟩

/-- **Corollary C.31**, (i) and (ii). `F1` and `F2` are the functions of the cited results (L1♭) and
(L2). With `c♭(n) = E/(25n)` (`flC`), for all large `n` and every `ℓ ≤ c♭(n) n`, the function `Ext♭`
of Definition C.29 is a `((1-c♭(n))n, 2^{-c♭(n)n})`-non-malleable extractor, and for every `z` exactly
`2^{2n-ℓ-2}` pairs `(x, y)` satisfy `Ext♭(x, y) = z` and have the property that both `x` and `y`
begin with `1`. -/
theorem corollary_C_31 {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) (F1 : CB17Fam C cv) (F2 : IEFam αie Cie) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < flC C n ∧ ∀ l : ℕ, (l : ℝ) ≤ flC C n * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (flN1 C n) ≃ L) (eK : Bits (flR C n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExtFlat F1 F2 n eL eK l) ((1 - flC C n) * n) ((2 : ℝ) ^ (-(flC C n * n))) ∧
      ∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
        FirstOne p.1 ∧ FirstOne p.2 ∧ paperExtFlat F1 F2 n eL eK l p.1 p.2 = z).card * 2 ^ (l + 2) =
          2 ^ (2 * n) := by
  obtain ⟨n₀, h⟩ := corollary_C_31_unif hC hcv hai0 hai1 hCie F1.d₀ F2.n₀
  exact ⟨n₀, h F1 F2 le_rfl le_rfl⟩

/-- **Theorem 4.3(b) with a uniform threshold**: as `theorem_4_3_b`, where `n₀` depends on the
functions `F1`, `F2` of (L1♭), (L2) only through bounds `d0`, `n0'` on their thresholds. -/
theorem theorem_4_3_b_unif {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∀ d0 n0' : ℕ, ∃ n₀ : ℕ,
      ∀ (F1 : CB17Fam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' → ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (flN1 C (3 * e)) ≃ L)
        (eK : Bits (flR C (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊cmsg * (flE C (3 * e) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExtFlat F1 F2 (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ cmsg * (flE C (3 * e) : ℝ) / 2 ≤ k ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        (∀ γ μ, C.Dec γ = some μ ↔
          (∃ x y : SL2 F, γ = ![iota eF x, iota eF y, iota eF (x * y)]) ∧
            FirstOne (γ 0) ∧ FirstOne (γ 1) ∧ Ext (γ 0) (γ 1) = target μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  have hcT : (0 : ℝ) < cTao := by linarith [one_le_cTao]
  refine ⟨1 / (3600000 * cTao), by positivity, fun d0 n0' => ?_⟩
  obtain ⟨n₀, h⟩ := explicit_main_flat one_le_cTao taoBSG hC hcv hai0 hai1 hCie d0 n0'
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

/-- **Theorem 4.3(b)**, without the running times: the explicit code without primes. Let `F` be a
field whose elements are the strings of `e ≥ n₀/3` bits, let `n = 3e`, let `𝔾 = SL₂(F)`, let
`E = ⌊σn/⌈log₂ n⌉⌋` be the integer of Definition C.29 (`flE`), let `k = ⌊c♭_msg E⌋`, and let `Ext♭`
be the extractor of Corollary C.31 with output length `20k` (written `19k + k`). There is a code `C`
with messages of `k` bits such that:
* `Dec(γ) = μ` if and only if `γ ∈ ℒ_𝔾`, the first two states begin with `1`, and
  `Ext♭(γ₁, γ₂) = 0^{19k} ‖ μ`; hence `C = Π[ℒ_𝔾 ∩ 𝒦, Ext♭]`;
* `Enc(μ)` is a uniformly random element of `Γ_μ = Dec⁻¹(μ)`;
* `C` is `ε`-continuously non-malleable against the super-strong oracle, with
  `ε(q) = min{1, 2^{1-k} + 10q·2^{-2k}}`.
Moreover `k ≥ 1` and `k ≥ c♭_msg E/2`. `F1` and `F2` are the functions of the cited results (L1♭)
and (L2); (T1) is proved (`taoBSG`). The constant `c♭_msg` is `1/(3.6·10⁶ c_T)`, with `c_T` the
constant of `taoBSG`. -/
theorem theorem_4_3_b {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∀ (F1 : CB17Fam C cv) (F2 : IEFam αie Cie), ∃ n₀ : ℕ, ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (flN1 C (3 * e)) ≃ L)
        (eK : Bits (flR C (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊cmsg * (flE C (3 * e) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExtFlat F1 F2 (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ cmsg * (flE C (3 * e) : ℝ) / 2 ≤ k ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        (∀ γ μ, C.Dec γ = some μ ↔
          (∃ x y : SL2 F, γ = ![iota eF x, iota eF y, iota eF (x * y)]) ∧
            FirstOne (γ 0) ∧ FirstOne (γ 1) ∧ Ext (γ 0) (γ 1) = target μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3_b_unif hC hcv hai0 hai1 hCie
  exact ⟨cmsg, h0, fun F1 F2 => ⟨_, (h F1.d₀ F2.n₀).choose_spec F1 F2 le_rfl le_rfl⟩⟩

end Paper
