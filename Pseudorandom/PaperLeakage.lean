/-
# Leakage for the two cases of Theorem 4.3, with no hypothesis

* `leakage_4_3_closed`, `leakage_4_3_b_closed`: the theorems `leakage_4_3` and `leakage_4_3_b` for the
  functions of (L1), (L1♭), (L2) that are defined and proved in Lean;
* `leakage_rate_4_3`, `leakage_rate_4_3_b`: the bounds of the paragraph "Our codes" of Appendix A.6 in the form `Ω(n)` and
  `Ω(n/log n)`, stated only with the definitions of Section 2 and of `Leakage/Def.lean`.
-/
import CnmcLean.PaperLeakage
import Pseudorandom.PaperMore

open Finset Filter Cnmc Cnmc.Explicit Prob.Li51 Prob.L17

namespace Paper

/-- **`leakage_4_3` with no hypothesis**, for the functions `liFam` and `hashFam`: leakage for the
code of `theorem_4_3_closed_full`. -/
theorem leakage_4_3_closed :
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
        (∀ μ, C.Enc μ =
          explicitEnc eF (paperSamp liFam (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)) μ) ∧
        (∀ (kind : Kind) (q lam : ℕ), C.IsLeakageSecure kind q lam (2 ^ lam *
          min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * (2 * q + 1 : ℕ) * (2 : ℝ) ^ (-(2 * k : ℝ))))) ∧
        ∀ (kind : Kind) (q : ℕ), q < 2 ^ (k - 1) →
          C.IsLeakageSecure kind q (k / 2) ((2 : ℝ) ^ (4 - (((k + 1) / 2 : ℕ) : ℝ))) := by
  obtain ⟨cmsg, h0, h⟩ := leakage_4_3 (αie := 1 / 10) (Cie := 12) liC_gt liCv_pos
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₀, hn⟩ := h liFam.d₀ exists_hash_threshold.choose
  exact ⟨cmsg, h0, n₀, fun KH _ _ eH hH => hn liFam (hashFam KH eH hH) le_rfl le_rfl⟩

/-- **`leakage_4_3_b` with no hypothesis**, for the functions `cb17Fam` and `hashFam`: leakage for the
code of `theorem_4_3_b_closed_full`. -/
theorem leakage_4_3_b_closed :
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
      1 ≤ k ∧ (cmsg : ℝ) * (flE C17 (3 * e) : ℝ) / 2 ≤ k ∧
        (k : ℝ) ≤ cmsg * (flE C17 (3 * e) : ℝ) ∧
      ∃ C : Code (fun _ : Fin 3 => Bits (3 * e)) (Bits k),
        C.Dec = explicitDec eF Ext ∧
        (∀ μ, C.Enc μ =
          explicitEnc eF (paperSampFlat cb17Fam (hashFam KH eH hH) (3 * e) eL eK (19 * k + k)) μ) ∧
        (∀ (kind : Kind) (q lam : ℕ), C.IsLeakageSecure kind q lam (2 ^ lam *
          min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * (2 * q + 1 : ℕ) * (2 : ℝ) ^ (-(2 * k : ℝ))))) ∧
        ∀ (kind : Kind) (q : ℕ), q < 2 ^ (k - 1) →
          C.IsLeakageSecure kind q (k / 2) ((2 : ℝ) ^ (4 - (((k + 1) / 2 : ℕ) : ℝ))) := by
  obtain ⟨cmsg, h0, h⟩ := leakage_4_3_b (αie := 1 / 10) (Cie := 12) C17_gt cv17_pos
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₀, hn⟩ := h cb17Fam.d₀ exists_hash_threshold.choose
  exact ⟨cmsg, h0, n₀, fun KH _ _ eH hH => hn cb17Fam (hashFam KH eH hH) le_rfl le_rfl⟩

/-- **Leakage of `Ω(n)` bits, case (a).** There is a constant `c > 0` such that, for all large
`n ∈ 3ℕ`, there is a code with three states of `n` bits and messages of `k ≥ cn` bits, that is
`(q, λ, 2^{-cn})`-leakage-secure against each of the three oracles for every `q ≤ 2^{cn}` and every
`λ ≤ cn`. -/
theorem leakage_rate_4_3 :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 3 ∣ n → n₀ ≤ n →
      ∃ (k : ℕ) (C : Code (fun _ : Fin 3 => Bits n) (Bits k)), c * n ≤ k ∧
        ∀ (kind : Kind) (q lam : ℕ), (q : ℝ) ≤ (2 : ℝ) ^ (c * n) → (lam : ℝ) ≤ c * n →
          C.IsLeakageSecure kind q lam ((2 : ℝ) ^ (-(c * n))) := by
  obtain ⟨c, h0, n₀, h⟩ := rate_4_3
  obtain ⟨n₁, h1⟩ := eventually_atTop.1 (ev_lin 3 c h0)
  refine ⟨c / 4, by positivity, max n₀ n₁, fun n h3 hn => ?_⟩
  obtain ⟨k, C, hk, hs⟩ := h n h3 (le_of_max_le_left hn)
  have hx := h1 n (le_of_max_le_right hn)
  have : NeZero k := ⟨by rintro rfl; norm_num at hk; linarith⟩
  rw [show c / 4 * (n : ℝ) = c * n / 4 by ring]
  exact ⟨k, C, by linarith, fun kind q lam hq hl => leakage_rate hx hs kind q lam hq hl⟩

/-- **Leakage of `Ω(n/log n)` bits, case (b).** There are constants `c₁, c₂ > 0` such that, for all
large `n ∈ 3ℕ`, there is a code with three states of `n` bits and messages of `k` bits, where
`c₁ n/log₂ n ≤ k ≤ c₂ n/log₂ n`, that is `(q, λ, 2^{-c₁ n/log₂ n})`-leakage-secure against each of the
three oracles for every `q ≤ 2^{c₁ n/log₂ n}` and every `λ ≤ c₁ n/log₂ n`. -/
theorem leakage_rate_4_3_b :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, 3 ∣ n → n₀ ≤ n →
      ∃ (k : ℕ) (C : Code (fun _ : Fin 3 => Bits n) (Bits k)),
        c₁ * (n / Real.logb 2 n) ≤ k ∧ (k : ℝ) ≤ c₂ * (n / Real.logb 2 n) ∧
        ∀ (kind : Kind) (q lam : ℕ), (q : ℝ) ≤ (2 : ℝ) ^ (c₁ * (n / Real.logb 2 n)) →
          (lam : ℝ) ≤ c₁ * (n / Real.logb 2 n) →
          C.IsLeakageSecure kind q lam ((2 : ℝ) ^ (-(c₁ * (n / Real.logb 2 n)))) := by
  obtain ⟨c₁, c₂, h1, h2, n₀, h⟩ := rate_4_3_b
  -- `n/log₂ n` tends to infinity
  have hT : ∀ᶠ n : ℕ in atTop, 3 ≤ c₁ * (n / Real.logb 2 n) := by
    have e1 := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound
      (show 0 < c₁ * Real.log 2 / 3 by have := Real.log_pos one_lt_two; positivity)
    filter_upwards [e1, eventually_ge_atTop 2] with n hn hn2
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have l2 := Real.log_pos one_lt_two
    have ln : 0 < Real.log n := Real.log_pos (by linarith)
    simp only [Function.comp_apply, id, Real.norm_eq_abs, abs_of_pos ln,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
    unfold Real.logb
    rw [div_div_eq_mul_div, ← mul_div_assoc, le_div_iff₀ ln]
    linarith
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hT
  refine ⟨c₁ / 4, c₂, by positivity, h2, max n₀ n₁, fun n h3 hn => ?_⟩
  obtain ⟨k, C, hk, hk2, hs⟩ := h n h3 (le_of_max_le_left hn)
  have hx := hn₁ n (le_of_max_le_right hn)
  generalize (n : ℝ) / Real.logb 2 n = T at hk hk2 hs hx ⊢
  have : NeZero k := ⟨by rintro rfl; norm_num at hk; linarith⟩
  rw [show c₁ / 4 * T = c₁ * T / 4 by ring]
  exact ⟨k, C, by linarith, hk2, fun kind q lam hq hl => leakage_rate hx hs kind q lam hq hl⟩

end Paper
