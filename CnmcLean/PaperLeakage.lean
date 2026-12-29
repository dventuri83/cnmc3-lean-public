/-
# Leakage (Appendix A.6): the statements

The definition is in `Leakage/Def.lean`, and the proof is in `Leakage/Proof.lean`.

* `proposition_A_5`: Proposition A.5; `leakage_oracles`: the paragraph after its proof, on the weak
  oracle;
* `proposition_A_6`: Proposition A.6, a secure code with three states does not tolerate
  `min_j n_j + 1` bits of leakage;
* `leakage_4_3`, `leakage_4_3_b`: the bounds for Theorem 4.3 in the paragraph "Our codes", for all functions of the
  cited results (L1), (L1♭), (L2). The statements with no hypothesis are in
  `Pseudorandom/PaperLeakage.lean`;
* `leakage_5_2`: the bounds for the random code of Theorem 5.2, in the same paragraph.
-/
import CnmcLean.Leakage.Attack
import CnmcLean.Leakage.Bounds
import CnmcLean.PaperTheoremsMore
import CnmcLean.Remarks.RandomCode

open Finset Cnmc Cnmc.Explicit

namespace Paper

/-- **Proposition A.5.** Fix the strong or the super-strong oracle, and assume that every alphabet
`Σ_i` has at least two elements. If the code is `(2q+1, ε)`-secure, then it is
`(q, λ, 2^λ ε)`-leakage-secure, for every `λ`. -/
theorem proposition_A_5 {t : ℕ} {Sg : Fin t → Type} [∀ i, Nontrivial (Sg i)] {M : Type}
    (C : Code Sg M) (kind : Kind) (hk : kind ≠ .weak) (q lam : ℕ) (ε : ℝ)
    (h : C.IsSecure kind (2 * q + 1) ε) : C.IsLeakageSecure kind q lam (2 ^ lam * ε) :=
  h.leakage hk lam

/-- **The other oracles** (Remark 2.4 with leakage): leakage security against the super-strong oracle
implies leakage security against the strong one, which implies leakage security against the weak one,
with the same parameters. -/
theorem leakage_oracles {t : ℕ} {Sg : Fin t → Type} {M : Type} (C : Code Sg M) (q lam : ℕ) (ε : ℝ) :
    (C.IsLeakageSecure .superStrong q lam ε → C.IsLeakageSecure .strong q lam ε) ∧
      (C.IsLeakageSecure .strong q lam ε → C.IsLeakageSecure .weak q lam ε) :=
  ⟨fun h => h.strong, fun h => h.weak⟩

/-- **Proposition A.6** (an upper bound on leakage). Let the code have three states and be
`(1 + n₁ + n₂ + n₃, ε)`-secure with `ε < 1` against the strong or the super-strong oracle `kind`, where
`n_j = ⌈log |Σ_j|⌉` (`nbits Sg j`). Then, for all `μ₀ ≠ μ₁`, there is a (deterministic) adversary that
makes no tampering query and leakage queries of total length `min_j n_j + 1`, and has advantage `1` in
the game with leakage, with each of the three oracles `kind'`. -/
theorem proposition_A_6 {Sg : Fin 3 → Type} [∀ j, Fintype (Sg j)] {M : Type} [Nontrivial M]
    (C : Code Sg M) (kind : Kind) (hk : kind ≠ .weak) {ε : ℝ} (hε : ε < 1)
    (hsec : C.IsSecure kind (1 + ∑ j, nbits Sg j) ε) (kind' : Kind) (μ₀ μ₁ : M) (hne : μ₀ ≠ μ₁) :
    ∃ a : LeakAlgorithm Sg M Bool 0 (univ.inf' univ_nonempty (nbits Sg) + 1),
      C.leakAdvantage kind' (fun _ _ => PMF.pure a) μ₀ μ₁ = 1 := by
  have hs : C.IsSecure .strong (1 + ∑ j, nbits Sg j) ε := by
    cases kind with
    | superStrong => exact hsec.strong
    | strong => exact hsec
    | weak => exact absurd rfl hk
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (nbits Sg)
  rw [hi]
  exact ⟨leakAttack C i (i + 1) μ₀, leakAttack_advantage C hε hs kind' hne (by fin_cases i <;> decide)⟩

/-- **Leakage for Theorem 4.3(a)**, for all functions `F1` of (L1) and `F2` of (L2). The code is that
of `theorem_4_3_full`: the decoder is `explicitDec` and the encoder is `explicitEnc`. For each of the
three oracles:
* the code is `(q, λ, 2^λ ε(2q+1))`-leakage-secure for all `q`, `λ`, where
  `ε(q) = min{1, 2^{1-k} + 10q·2^{-2k}}` is the bound of Theorem 4.3;
* the code is `(q, ⌊k/2⌋, 2^{4-⌈k/2⌉})`-leakage-secure for every `q < 2^{k-1}`. In Lean, `k / 2` is
  `⌊k/2⌋` and `(k + 1) / 2` is `⌈k/2⌉`. -/
theorem leakage_4_3 {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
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
        (∀ (kind : Kind) (q lam : ℕ), C.IsLeakageSecure kind q lam (2 ^ lam *
          min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * (2 * q + 1 : ℕ) * (2 : ℝ) ^ (-(2 * k : ℝ))))) ∧
        ∀ (kind : Kind) (q : ℕ), q < 2 ^ (k - 1) →
          C.IsLeakageSecure kind q (k / 2) ((2 : ℝ) ^ (4 - (((k + 1) / 2 : ℕ) : ℝ))) := by
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3_full hC hcv hai0 hai1 hCie
  refine ⟨cmsg, h0, fun d0 n0' => ?_⟩
  obtain ⟨n₀, hn⟩ := h d0 n0'
  refine ⟨n₀, fun F1 F2 hdF hnF e he F _ _ eF hF L K _ _ eL eK hL hK => ?_⟩
  obtain ⟨h1, h2, h3, D, hD, hE, -, hs, -⟩ := hn F1 F2 hdF hnF e he F eF hF L K eL eK hL hK
  exact ⟨h1, h2, h3, D, hD, hE, leakage_of_cnm h1 hs⟩

/-- **Leakage for Theorem 4.3(b)**, for all functions `F1` of (L1♭) and `F2` of (L2). The clauses are
those of `leakage_4_3`, for the code of `theorem_4_3_b_full`, with `k = ⌊c♭_msg E⌋`. -/
theorem leakage_4_3_b {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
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
        (∀ (kind : Kind) (q lam : ℕ), C.IsLeakageSecure kind q lam (2 ^ lam *
          min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * (2 * q + 1 : ℕ) * (2 : ℝ) ^ (-(2 * k : ℝ))))) ∧
        ∀ (kind : Kind) (q : ℕ), q < 2 ^ (k - 1) →
          C.IsLeakageSecure kind q (k / 2) ((2 : ℝ) ^ (4 - (((k + 1) / 2 : ℕ) : ℝ))) := by
  obtain ⟨cmsg, h0, h⟩ := theorem_4_3_b_full hC hcv hai0 hai1 hCie
  refine ⟨cmsg, h0, fun d0 n0' => ?_⟩
  obtain ⟨n₀, hn⟩ := h d0 n0'
  refine ⟨n₀, fun F1 F2 hdF hnF e he F _ _ eF hF L K _ _ eL eK hL hK => ?_⟩
  obtain ⟨h1, h2, h3, D, hD, hE, -, hs, -⟩ := hn F1 F2 hdF hnF e he F eF hF L K eL eK hL hK
  exact ⟨h1, h2, h3, D, hD, hE, leakage_of_cnm h1 hs⟩

/-- **Leakage for the random code of Theorem 5.2.** With the notation and the probability of
`theorem_5_2`, the sampled code is, for each of the three oracles:
* `(q, λ, 2^λ ε(2q+1))`-leakage-secure for all `q`, `λ`, where
  `ε(q) = min{1, 2m^{-5/384} + 6q·m^{-3/128}}` and `m = 2^n`;
* `(q, ⌊n/192⌋, 2^{1-n/128} + 6(2q+1)·2^{-7n/384})`-leakage-secure for all `q`. -/
theorem leakage_5_2 (n : ℕ) (hn : 128 ∣ n) (hn' : 1536 ≤ n) :
    1 - 2 * ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 64 : ℝ)) ≤
      ThreeState.prob (Q := Bits n) (M := Bits (n / 128)) (((2 ^ n : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)))
        fun Pres lab => ∃ C : Code (fun _ : Fin 3 => Bits n) (Bits (n / 128)),
          C.Dec = ThreeState.dec Pres lab ∧
          (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits n)) (h : Γμ.Nonempty),
            (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
          (∀ (kind : Kind) (q lam : ℕ), C.IsLeakageSecure kind q lam (2 ^ lam *
            min 1 (2 * ((2 ^ n : ℕ) : ℝ) ^ (-(5 / 384 : ℝ)) +
              6 * ((2 * q + 1 : ℕ) : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ (-(3 / 128 : ℝ))))) ∧
          ∀ (kind : Kind) (q : ℕ), C.IsLeakageSecure kind q (n / 192)
            ((2 : ℝ) ^ (1 - (n : ℝ) / 128) +
              6 * (2 * q + 1) * (2 : ℝ) ^ (-(7 * (n : ℝ) / 384))) := by
  have hp := pRandom_mem n
  refine (theorem_5_2 n hn hn').trans (ThreeState.prob_mono hp.1 hp.2 fun Pres lab hC => ?_)
  obtain ⟨C, hD, hE, hs⟩ := hC
  have : NeZero (n / 128) := ⟨by omega⟩
  have h1 := fun (kind : Kind) (q lam : ℕ) => (hs (2 * q + 1)).leakage_all kind lam
  exact ⟨C, hD, hE, h1, fun kind q => (h1 kind q (n / 192)).mono le_rfl le_rfl
    (leakage_random_bound n q)⟩

end Paper
