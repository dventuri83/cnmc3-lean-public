/-
# Theorem 4.3 with the extractor of Theorem 2.8 (end of Appendix C.6)
-/
import CnmcLean.Explicit.NMExtLink
import CnmcLean.Explicit.Main

open Finset

namespace Cnmc

namespace Explicit

/-- The encodings of field elements in Definition 4.1 and Definition C.27 exist: the coordinates in an
`𝔽₂`-basis of `𝔽_{2^a}`, `a ≥ 1`. -/
theorem encodings_exist {a : ℕ} (ha : a ≠ 0) :
    ∃ (L : Type) (_ : Field L) (e : Bits a ≃ L), XorAdd e := by
  obtain ⟨L, i, -, e, he⟩ := exists_xorAdd ha
  exact ⟨L, i, e, he⟩

lemma isCNM_min {t : ℕ} {Sg : Fin t → Type} {M : Type} {C : Paper.Code Sg M} {kind : Paper.Kind}
    {ε : ℕ → ℝ} (h : ∀ q, C.IsSecure kind q (ε q)) : C.IsCNM kind (fun q => min 1 (ε q)) :=
  fun q μ₀ μ₁ hne A => le_min (C.advantage_le_one _ _ _ _) (h q μ₀ μ₁ hne A)

/-- **Theorem 4.3** (explicit 3-split-state code), without the running times, from (T1), (L1), (L2).
The constant `c_msg` depends only on the constants of (T1), (L1) and (L2). The threshold `n₀`
depends also on bounds `d0`, `n0'` for the thresholds `F1.d₀`, `F2.n₀` of (L1) and (L2), and on
nothing else of `F1` and `F2`. For every `n = 3e ≥ n₀`, every field `F`
whose elements are strings of `e` bits, and the extractor of Definition C.27 with output length
`20k`, the code `Π[ℒ_𝔾 ∩ 𝒦, Ext]` is `ε`-continuously non-malleable against the super-strong
oracle, with `ε(q) = min{1, 2^{1-k} + 10q·2^{-2k}}`. -/
theorem explicit_main {cT C cv αie Cie : ℝ} (hcT : 1 ≤ cT) (hT1 : TaoBSG.{0} cT)
    (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie) (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ cmsg : ℝ, 0 < cmsg ∧ ∀ d0 n0' : ℕ, ∃ n₀ : ℕ,
      ∀ (F1 : CBFam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' → ∀ e : ℕ,
      n₀ ≤ 3 * e → ∀ (F : Type) [Field F] [DecidableEq F] (eF : Bits e ≃ F), XorAdd eF →
      ∀ (L K : Type) [Field L] [Field K] (eL : Bits (shN1 C (3 * e)) ≃ L)
        (eK : Bits (shR C (3 * e)) ≃ K), XorAdd eL → XorAdd eK →
      letI : Fintype F := Fintype.ofEquiv _ eF
      let k : ℕ := ⌊cmsg * ((3 * e : ℕ) : ℝ)⌋₊
      let Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k) :=
        paperExt F1 F2 (3 * e) eL eK (19 * k + k)
      1 ≤ k ∧ cmsg * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧
      (∀ m, ((explicitCode eF Ext).cls m).card * 2 ^ (20 * k + 2) = 2 ^ (2 * (3 * e))) ∧
      ∃ h : ∀ m, ((explicitCode eF Ext).cls m).Nonempty,
        ((explicitCode eF Ext).code h).IsCNM .superStrong
          (fun q => min 1 ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)))) := by
  obtain ⟨c, hc0, hc4, hext⟩ := extractor_theorem hC hcv hai0 hai1 hCie
  have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hc4' : (c : ℝ) ≤ 1 / 4 := by
    have : ((c : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hc4
    simpa using this
  have hcT0 : 0 < cT := by linarith
  refine ⟨(c : ℝ) / 24 / (100 * cT) / 60, by positivity, fun d0 n0' => ?_⟩
  obtain ⟨next, hnext⟩ := hext d0 n0'
  set cmsg : ℝ := (c : ℝ) / 24 / (100 * cT) / 60 with hcmsg
  refine ⟨max next (max 8 ⌈11 / cmsg⌉₊),
    fun F1 F2 hdF hnF e he F _ _ eF hF L K _ _ eL eK hL hK => ?_⟩
  letI : Fintype F := Fintype.ofEquiv _ eF
  haveI : CharP F 2 := hF.charP
  have h1 := le_of_max_le_left he
  have h2 := le_of_max_le_left (le_of_max_le_right he)
  have h3 := le_of_max_le_right (le_of_max_le_right he)
  obtain ⟨a1, a2, a3, a4⟩ := explicit_code hcT hT1 hc0' hc4' hcmsg (e := e) (by exact_mod_cast h2)
    ((Nat.le_ceil _).trans (by exact_mod_cast h3)) eF hF rfl
  obtain ⟨b1, b2⟩ := hnext F1 F2 hdF hnF (3 * e) h1 _ a3 L K eL eK hL hK
  obtain ⟨h, hs⟩ := a4 _ b1
  exact ⟨by omega, a2, card_cls_explicit (by omega) hF b2, h, isCNM_min hs⟩

end Explicit

end Cnmc
