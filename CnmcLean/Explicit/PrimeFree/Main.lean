/-
# Theorem 4.3(b): the explicit code without primes

The proof of Theorem 4.3 (`explicit_code`, Appendix C.6) is non-asymptotic in the constant `c` of the
extractor. Case (b) applies it, for each `n`, with `c = c♭(n) = E/(25n)` and with the extractor of
Corollary C.31 (`extractor_theorem_flat`).
-/
import CnmcLean.Explicit.PrimeFree.Layout
import CnmcLean.Explicit.Explicit43

open Finset Filter

namespace Cnmc

namespace Explicit

set_option maxHeartbeats 1000000 in
/-- **Theorem 4.3(b)** (explicit 3-split-state code without primes), without the running times, from
(T1), (L1♭) and (L2). With `c♭_msg = 1/(3.6·10⁶ c_T)` and `k = ⌊c♭_msg E⌋`, for every `n = 3e ≥ n₀`,
every field `F` whose elements are strings of `e` bits, and the extractor `Ext♭` of Definition C.29
with output length `20k`, the code `Π[ℒ_𝔾 ∩ 𝒦, Ext♭]` is `ε`-continuously non-malleable against
the super-strong oracle, with `ε(q) = min{1, 2^{1-k} + 10q·2^{-2k}}`. -/
theorem explicit_main_flat {cT C cv αie Cie : ℝ} (hcT : 1 ≤ cT) (hT1 : TaoBSG.{0} cT)
    (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie) (hai1 : αie < 1) (hCie : 0 < Cie)
    (d0 n0' : ℕ) : ∃ n₀ : ℕ,
      ∀ (F1 : CB17Fam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' → ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (flN1 C (3 * e)) ≃ L)
        (eK : Bits (flR C (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      letI : Fintype F := Fintype.ofEquiv _ eF
      let k : ℕ := ⌊1 / (3600000 * cT) * (flE C (3 * e) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExtFlat F1 F2 (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ 1 / (3600000 * cT) * (flE C (3 * e) : ℝ) / 2 ≤ k ∧
      (∀ m, ((explicitCode eF Ext).cls m).card * 2 ^ (20 * k + 2) = 2 ^ (2 * (3 * e))) ∧
      ∃ h : ∀ m, ((explicitCode eF Ext).cls m).Nonempty,
        ((explicitCode eF Ext).code h).IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  have hcT0 : 0 < cT := by linarith
  have hC0 : 0 < C := by linarith
  obtain ⟨N0, hN0⟩ := extractor_theorem_flat hC hcv hai0 hai1 hCie d0 n0'
  set cF : ℝ := 1 / (3600000 * cT) with hcF
  have hcF0 : 0 < cF := by positivity
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (ev_flE_ge hC0 (11 / cF))
  refine ⟨max N0 (max N1 8), fun F1 F2 hdF hnF e he F _ _ eF hF L K _ _ eL eK hL hK => ?_⟩
  letI : Fintype F := Fintype.ofEquiv _ eF
  haveI : CharP F 2 := hF.charP
  have h0 : N0 ≤ 3 * e := le_of_max_le_left he
  have h1 : N1 ≤ 3 * e := le_of_max_le_left (le_of_max_le_right he)
  have h8 : 8 ≤ 3 * e := le_of_max_le_right (le_of_max_le_right he)
  obtain ⟨hc0, hext⟩ := hN0 F1 F2 hdF hnF (3 * e) h0
  have hE11 := hN1 (3 * e) h1
  have hcn : flC C (3 * e) * ((3 * e : ℕ) : ℝ) = (flE C (3 * e) : ℝ) / 25 := flC_mul (by omega)
  have hcmsg : flC C (3 * e) / 24 / (100 * cT) / 60 = flC C (3 * e) / 24 / (100 * cT) / 60 := rfl
  have hcm0 : 0 < flC C (3 * e) / 24 / (100 * cT) / 60 := by positivity
  have hcmn : flC C (3 * e) / 24 / (100 * cT) / 60 * ((3 * e : ℕ) : ℝ) =
      cF * flE C (3 * e) := by
    have : flC C (3 * e) / 24 / (100 * cT) / 60 * ((3 * e : ℕ) : ℝ) =
        flC C (3 * e) * ((3 * e : ℕ) : ℝ) / 24 / (100 * cT) / 60 := by ring
    rw [this, hcn, hcF]; field_simp; ring
  have hk : ⌊cF * (flE C (3 * e) : ℝ)⌋₊ =
      ⌊flC C (3 * e) / 24 / (100 * cT) / 60 * ((3 * e : ℕ) : ℝ)⌋₊ := by rw [hcmn]
  have h11 : 11 / (flC C (3 * e) / 24 / (100 * cT) / 60) ≤ ((3 * e : ℕ) : ℝ) := by
    rw [div_le_iff₀ hcm0, mul_comm, hcmn]
    rwa [div_le_iff₀ hcF0, mul_comm] at hE11
  obtain ⟨a1, a2, a3, a4⟩ := explicit_code hcT hT1 hc0 ((flC_le C (3 * e)).trans (by norm_num))
    hcmsg (e := e) (by exact_mod_cast h8) h11 eF hF hk
  obtain ⟨b1, b2⟩ := hext _ a3 L K eL eK hL hK
  obtain ⟨h, hs⟩ := a4 _ b1
  refine ⟨by omega, ?_, card_cls_explicit (by omega) hF b2, h, isCNM_min hs⟩
  rw [hcmn] at a2; exact a2

end Explicit

end Cnmc
