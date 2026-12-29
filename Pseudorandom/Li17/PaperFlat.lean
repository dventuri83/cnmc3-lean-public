/-
# Theorem 4.3(b) and Corollary C.31 without the hypothesis (L1♭)

`Prob.L17.cb17Fam : CB17Fam C17 cv17` is the explicit prime-free correlation breaker of
`Pseudorandom/Li17/` (a variant of [Li17, Lemma 5.3] without the GUV condenser; see `NOTES.md`).
Plugged into `Paper.theorem_4_3_b` and `Paper.corollary_C_31` (`CnmcLean/PaperTheoremsFlat.lean`),
it removes the hypothesis (L1♭); with `hashFam` for (L2) both functions are named:

* `theorem_4_3_b_closed`: Theorem 4.3(b) for the extractor `paperExtFlat cb17Fam (hashFam KH eH hH)`;
* `corollary_C_31_closed`: Corollary C.31 for the same extractor;
* `theorem_4_3_b_exists`: the existence form, with only the definitions of Section 2 and `flE`.

As in `Pseudorandom/Li51/PaperLi.lean`, the fields `KH j = 𝔽_{2^{j+1}}` of the hash and their
encodings are parameters: the statements hold for every choice. The constant (`cmsg`) and the
threshold `n₀` are chosen before the fields, as in the paper, where they are absolute: they do not
depend on the fields of the hash (the proof uses the hash only through its threshold
`exists_hash_threshold`, which does not mention the fields).
-/
import CnmcLean.PaperTheoremsFlat
import CnmcLean.Explicit.PrimeFree.Sampler
import CnmcLean.Explicit.Algorithms
import Pseudorandom.Li17.Final

open Finset Cnmc Cnmc.Explicit Prob.L17

namespace Paper

lemma C17_gt : 1 < C17 := by unfold C17; norm_num
lemma cv17_pos : 0 < cv17 := by unfold cv17; norm_num

section Closed


/-- **Corollary C.31**, (i), (ii) and (iii), for the extractor
`paperExtFlat cb17Fam (hashFam KH eH hH)`. (iii) is for the sampler `paperSampFlat`
(`Explicit/PrimeFree/Sampler.lean`): on input `z` it outputs a uniform pair of `onePre Ext z`. -/
theorem corollary_C_31_closed :
    ∃ n₀ : ℕ, ∀ (KH : ℕ → Type) [∀ j, Field (KH j)] [∀ j, DecidableEq (KH j)]
      (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j)),
    ∀ n : ℕ, n₀ ≤ n → 0 < flC C17 n ∧ ∀ l : ℕ, (l : ℝ) ≤ flC C17 n * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (flN1 C17 n) ≃ L) (eK : Bits (flR C17 n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExtFlat cb17Fam (hashFam KH eH hH) n eL eK l) ((1 - flC C17 n) * n)
        ((2 : ℝ) ^ (-(flC C17 n * n))) ∧
      (∀ z : Bits l, (univ.filter fun p : Bits n × Bits n =>
        FirstOne p.1 ∧ FirstOne p.2 ∧
          paperExtFlat cb17Fam (hashFam KH eH hH) n eL eK l p.1 p.2 = z).card * 2 ^ (l + 2) =
          2 ^ (2 * n)) ∧
      ∀ z : Bits l, ∃ h : (onePre (paperExtFlat cb17Fam (hashFam KH eH hH) n eL eK l) z).Nonempty,
        paperSampFlat cb17Fam (hashFam KH eH hH) n eL eK l z =
          unif (onePre (paperExtFlat cb17Fam (hashFam KH eH hH) n eL eK l) z) h := by
  obtain ⟨n₀, hn⟩ := corollary_C_31_unif (αie := 1 / 10) (Cie := 12) C17_gt cv17_pos
    (by norm_num) (by norm_num) (by norm_num) cb17Fam.d₀ exists_hash_threshold.choose
  obtain ⟨n₁, hs⟩ := layout_sizes_flat (C := C17) (by linarith [C17_gt])
  refine ⟨max n₀ n₁, fun KH _ _ eH hH n hn01 => ?_⟩
  obtain ⟨hc, hn⟩ := hn cb17Fam (hashFam KH eH hH) le_rfl le_rfl n (le_of_max_le_left hn01)
  obtain ⟨hlay, hr, hr1⟩ := hs n (le_of_max_le_right hn01)
  refine ⟨hc, fun l hl L K _ _ eL eK hL hK => ?_⟩
  obtain ⟨hnm, hbal⟩ := hn l hl L K eL eK hL hK
  exact ⟨hnm, hbal, fun z => paperSampFlat_uniform cb17Fam KH eH hH eL eK l hlay hr hr1
    (oneBalanced_lastOne hbal) z⟩

/-- **Theorem 4.3(b)** for the explicit code built from `paperExtFlat cb17Fam (hashFam KH eH hH)`:
no hypothesis besides the parameters (fields and their encodings) of the construction. The decoder
and the encoder are the algorithms of Definition 4.2 (`explicitDec`, and `explicitEnc` with the
sampler `paperSampFlat` of Corollary C.31(iii)); the third clause is Lemma C.23. -/
theorem theorem_4_3_b_closed :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∃ n₀ : ℕ,
    ∀ (KH : ℕ → Type) [∀ j, Field (KH j)] [∀ j, DecidableEq (KH j)]
      (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j)),
    ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (flN1 C17 (3 * e)) ≃ L)
        (eK : Bits (flR C17 (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      let k : ℕ := ⌊cmsg * (flE C17 (3 * e) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExtFlat cb17Fam (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ cmsg * (flE C17 (3 * e) : ℝ) / 2 ≤ k ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        C.Dec = explicitDec eF Ext ∧
        (∀ μ, C.Enc μ =
          explicitEnc eF (paperSampFlat cb17Fam (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)) μ) ∧
        (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits (3 * e))) (h : Γμ.Nonempty),
          (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3_b_unif (αie := 1 / 10) (Cie := 12) C17_gt cv17_pos
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₀, hn⟩ := h cb17Fam.d₀ exists_hash_threshold.choose
  obtain ⟨n₁, hs⟩ := layout_sizes_flat (C := C17) (by linarith [C17_gt])
  refine ⟨cmsg, h0, max n₀ n₁, fun KH _ _ eH hH e he F _ _ eF hF L K _ _ eL eK hL hK => ?_⟩
  obtain ⟨hk1, hk2, C, hdec, henc, hcnm⟩ := hn cb17Fam (hashFam KH eH hH) le_rfl le_rfl e
    (le_of_max_le_left he) F eF hF L K eL eK hL hK
  obtain ⟨hlay, hr, hr1⟩ := hs (3 * e) (le_of_max_le_right he)
  haveI := Fintype.ofEquiv _ eF
  haveI := hF.charP
  obtain ⟨hD, hE⟩ := code_algorithmic (by omega) hF _ _
    (fun μ => paperSampFlat_uniform cb17Fam KH eH hH eL eK _ hlay hr hr1
      (lastOne_of_code hk1 _ C hdec henc) (target μ)) C hdec henc
  exact ⟨hk1, hk2, C, hD, hE, henc, hcnm⟩

end Closed

/-! ### Existence form of case (b)

As `theorem_4_3_exists_li` for case (a): only the definitions of Section 2 (and the length `flE`
of Definition C.29, through `k`), no hypothesis. The fields of the hash and of the code are chosen
in the proof. -/

/-- One choice of the fields `𝔽_{2^{j+1}}` of the hash, with encodings that send xor to the sum. -/
lemma hash_fields_exist : ∃ (KH : ℕ → Type) (_ : ∀ j, Field (KH j)) (_ : ∀ j, DecidableEq (KH j))
    (eH : ∀ j, Bits (j + 1) ≃ KH j), ∀ j, XorAdd (eH j) := by
  classical
  choose K iF e h using fun j : ℕ => encodings_exist (a := j + 1) (by omega)
  exact ⟨K, iF, fun _ => Classical.decEq _, e, h⟩

/-- **Theorem 4.3(b), existence**: for all large `n ∈ 3ℕ` there is a 3-state code with messages of
`k = ⌊c♭_msg E⌋` bits, `E = flE C17 n`, that is `ε`-continuously non-malleable against the
super-strong oracle, with `ε(q) = min{1, 2^{1-k} + 10q·2^{-2k}}`, and `ε(q) ≤ 2^{4-k}` for `q ≤ 2^k`. -/
theorem theorem_4_3_b_exists :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 3 ∣ n → n₀ ≤ n →
      ∃ (k : ℕ) (C : Code (fun _ : Fin 3 => Bits n) (Bits k)),
        k = ⌊cmsg * (flE C17 n : ℝ)⌋₊ ∧ 1 ≤ k ∧ cmsg * (flE C17 n : ℝ) / 2 ≤ k ∧
        C.IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) ∧
        ∀ q : ℕ, q ≤ 2 ^ k → C.IsSecure .superStrong q ((2 : ℝ) ^ (4 - (k : ℝ))) := by
  obtain ⟨KH, _, _, eH, hH⟩ := hash_fields_exist
  obtain ⟨cmsg, h0, n₀, h⟩ := theorem_4_3_b_closed
  specialize h KH eH hH
  obtain ⟨n₁, hs⟩ := layout_sizes_flat (C := C17) (by linarith [C17_gt])
  refine ⟨cmsg, h0, max (max n₀ n₁) 3, fun n h3 hn => ?_⟩
  obtain ⟨e, rfl⟩ := h3
  have hn0 := le_of_max_le_left (le_of_max_le_left hn)
  have hn3 := le_of_max_le_right hn
  obtain ⟨-, hr, hr1⟩ := hs (3 * e) (le_of_max_le_right (le_of_max_le_left hn))
  obtain ⟨F, _, eF, hF⟩ := encodings_exist (a := e) (by omega)
  obtain ⟨L, _, eL, hL⟩ := encodings_exist (a := flN1 C17 (3 * e)) (by omega)
  obtain ⟨K, _, eK, hK⟩ := encodings_exist (a := flR C17 (3 * e)) (by omega)
  classical
  obtain ⟨h1, h2, code, -, -, -, hcnm⟩ := h e hn0 F eF hF L K eL eK hL hK
  refine ⟨_, code, rfl, h1, h2, hcnm, fun q hq μ₀ μ₁ hne A => ?_⟩
  exact ((hcnm q μ₀ μ₁ hne A).trans (min_le_right _ _)).trans (error_le hq)

end Paper
