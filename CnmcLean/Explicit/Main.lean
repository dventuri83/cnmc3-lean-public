/-
# The explicit 3-split-state code (Theorem 4.3)

The proof follows Steps (1)-(7) of the proof of Theorem 4.3 in Appendix C.6. The external results
enter as hypotheses, never as axioms: `TaoBSG cT` is (T1), and the extractor enters through
property (i) of Theorem 2.8. (`Theorem28.lean` proves Theorem 2.8 from (L1) and (L2), and
`Explicit43.lean` puts the two together.)
-/
import CnmcLean.Explicit.Encoder

open Finset

namespace Cnmc

namespace Explicit

section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Lemma C.19, in the form used by `few_rich`. -/
lemma sl2_classes (hq : 4 ≤ Fintype.card F) (d : SL2 F) (hd : d ≠ 1) :
    ∃ S : Finset (SL2 F), (Fintype.card (SL2 F) : ℝ) / 2 ≤ S.card ∧
      ∀ g ∈ S, ∃ k₁ k₂ : SL2 F, (k₁ * d * k₁⁻¹) * (k₂ * d * k₂⁻¹) = g :=
  ⟨univ.filter (fun g => tr2 g ≠ 0), card_tr_ne_zero hq, fun _ hg =>
    class_mul_class hd (Finset.mem_filter.1 hg).2⟩

/-- Lemma C.9(b): `|𝒦| ≥ m³/8`. -/
lemma card_Kbox {e : ℕ} (he : 0 < e) (eF : Bits e ≃ F)
    (hG : (2 : ℝ) ^ (3 * e) / 2 ≤ Fintype.card (SL2 F)) :
    ((2 : ℝ) ^ (3 * e)) ^ 3 / 8 ≤ (box (Kbox eF)).card := by
  have h1 : ((SigOne (3 * e)).card : ℝ) = 2 ^ (3 * e) / 2 := by
    rw [eq_div_iff two_ne_zero]; exact_mod_cast card_SigOne (n := 3 * e) (by omega)
  have h2 : ((univ.image (iota eF)).card : ℝ) = Fintype.card (SL2 F) := by
    rw [Finset.card_image_of_injective _ iota_injective, Finset.card_univ]
  have h3 : ((box (Kbox eF)).card : ℝ) =
      (SigOne (3 * e)).card * (SigOne (3 * e)).card * (univ.image (iota eF)).card := by
    rw [Fintype.card_piFinset, Fin.prod_univ_three]; push_cast; rfl
  rw [h3, h1, h2]
  have h4 : (0 : ℝ) < 2 ^ (3 * e) := by positivity
  calc ((2 : ℝ) ^ (3 * e)) ^ 3 / 8 =
        2 ^ (3 * e) / 2 * (2 ^ (3 * e) / 2) * (2 ^ (3 * e) / 2) := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 2000000 in
/-- **Theorem 4.3** for every extractor with property (i) of Theorem 2.8, without the running
times. Here `cT` is the constant of (T1) and `c` the one of Theorem 2.8. The constants are those of
Step (1): `β = c/4`, `η = c/24`, `c_NR = η/(100 cT)`, `c_msg = c_NR/60` and `n₀ = max{8, 11/c_msg}`. -/
theorem explicit_code {cT c : ℝ} (hcT : 1 ≤ cT) (hT1 : TaoBSG.{0} cT) (hc0 : 0 < c)
    (hc4 : c ≤ 1 / 4) {cmsg : ℝ} (hcmsg : cmsg = c / 24 / (100 * cT) / 60) {e : ℕ}
    (hn8 : (8 : ℝ) ≤ ((3 * e : ℕ) : ℝ)) (hn11 : 11 / cmsg ≤ ((3 * e : ℕ) : ℝ))
    (eF : Bits e ≃ F) (hF : XorAdd eF) {k : ℕ} (hk : k = ⌊cmsg * ((3 * e : ℕ) : ℝ)⌋₊) :
    10 ≤ k ∧ cmsg * ((3 * e : ℕ) : ℝ) / 2 ≤ k ∧
      ((19 * k + k : ℕ) : ℝ) ≤ c * ((3 * e : ℕ) : ℝ) ∧
      ∀ Ext : Bits (3 * e) → Bits (3 * e) → Bits (19 * k + k),
        IsNMExt Ext ((1 - c) * ((3 * e : ℕ) : ℝ)) ((2 : ℝ) ^ (-(c * ((3 * e : ℕ) : ℝ)))) →
        ∃ h : ∀ m, ((explicitCode eF Ext).cls m).Nonempty, ∀ q : ℕ,
          ((explicitCode eF Ext).code h).IsSecure .superStrong q
            ((2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ))) := by
  -- (1) the constants
  obtain ⟨η, hη⟩ : ∃ η, η = c / 24 := ⟨_, rfl⟩
  obtain ⟨cNR, hcNR⟩ : ∃ cNR, cNR = η / (100 * cT) := ⟨_, rfl⟩
  have hcm : cmsg = cNR / 60 := by rw [hcmsg, hcNR, hη]
  have hcT0 : 0 < cT := by linarith
  have hη0 : 0 < η := by rw [hη]; positivity
  have hcNR0 : 0 < cNR := by rw [hcNR]; positivity
  have hcm0 : 0 < cmsg := by rw [hcm]; positivity
  have hCc : cT * cNR = η / 100 := by rw [hcNR]; field_simp
  have hcNRη : cNR ≤ η / 100 := by rw [← hCc]; nlinarith
  -- (2) consequences of `n ≥ n₀`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 3 * e := ⟨_, rfl⟩
  rw [← hn] at hn8 hn11 hk
  have hcast : ((3 * e : ℕ) : ℝ) = n := by rw [hn]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [hn, h] at hn8; norm_num at hn8
    · exact h
  have hcmn : 11 ≤ cmsg * n := by rwa [div_le_iff₀ hcm0, mul_comm] at hn11
  have hk1 : (k : ℝ) ≤ cmsg * n := by rw [hk]; exact Nat.floor_le (by positivity)
  have hk2 : cmsg * n < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  have hk10 : 10 ≤ k := by
    have : (10 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk10' : (10 : ℝ) ≤ k := by exact_mod_cast hk10
  have hkc : (k : ℝ) ≤ cNR * n / 60 := by rw [hcm] at hk1; linarith
  have hcNRn : 600 ≤ cNR * n := by linarith
  have hηn : 600 * (100 * cT) ≤ η * n := by
    have : η * n = cNR * n * (100 * cT) := by rw [hcNR]; field_simp
    rw [this]; gcongr
  have hηcn : c * n = 24 * (η * n) := by rw [hη]; ring
  have hcNRn' : cNR * n ≤ η * n / 100 := by nlinarith
  have hη96 : η ≤ 1 / 96 := by linarith
  have hηn1 : η * n ≤ n / 96 := by nlinarith
  refine ⟨hk10, by rw [hcast]; linarith, by rw [hcast]; push_cast; nlinarith, fun Ext hE => ?_⟩
  -- the field and the group
  have hFc : Fintype.card F = 2 ^ e := by rw [← Fintype.card_congr eF, card_bits]
  have hq : (Fintype.card F : ℝ) = P2 e := by rw [hFc, P2_nat]; push_cast; rfl
  have hn3' : (n : ℝ) = 3 * e := by rw [hn]; push_cast; rfl
  have he3 : 3 ≤ e := by
    have : (3 : ℝ) ≤ e := by linarith
    exact_mod_cast this
  have hq8 : 8 ≤ Fintype.card F := by
    rw [hFc]; exact (by norm_num : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by norm_num) he3)
  have hq8' : (8 : ℝ) ≤ P2 e := by rw [← hq]; exact_mod_cast hq8
  have hν : (2 : ℝ) ^ n = P2 e ^ 3 := by rw [← P2_nat, P2_pow, hn3']; congr 1; push_cast; ring
  have hG : (Fintype.card (SL2 F) : ℝ) = P2 e ^ 3 - P2 e := by
    rw [card_SL2, Nat.cast_sub (Nat.le_self_pow (by norm_num) _), Nat.cast_pow, hq]
  have hGν : (Fintype.card (SL2 F) : ℝ) ≤ (2 : ℝ) ^ n := by rw [hG, hν]; linarith
  have hGν2 : (2 : ℝ) ^ n / 2 ≤ Fintype.card (SL2 F) := by
    rw [hG, hν]; nlinarith [mul_self_nonneg (P2 e), mul_pos (P2_pos e) (P2_pos e)]
  have hG0 : (0 : ℝ) < Fintype.card (SL2 F) := by exact_mod_cast Fintype.card_pos
  have hD : ((2 : ℝ) ^ n) ^ (1 / 3 : ℝ) / 2 ≤ ((Fintype.card F - 1 : ℕ) : ℝ) := by
    have e1 : ((2 : ℝ) ^ n) ^ (1 / 3 : ℝ) = P2 e := by rw [nu_rpow, hn3']; congr 1; ring
    rw [e1, Nat.cast_sub (by omega), hq]; push_cast; linarith
  have hquasi := sl2_quasirandom (F := F)
  subst hn
  have hQ : Fintype.card (Bits (3 * e)) = 2 ^ (3 * e) := card_bits _
  -- (3) the extractor
  have hε1 : (2 : ℝ) ^ (-(c * ((3 * e : ℕ) : ℝ))) ≤ (2 : ℝ) ^ (-(60 * k : ℝ)) :=
    P2_mono (by linarith)
  have hε2 : (2 : ℝ) ^ (-(c * ((3 * e : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ (-(46 * k : ℝ) - c / 4 * ((3 * e : ℕ) : ℝ) - 5) := P2_mono (by nlinarith)
  -- (4) the partial Latin square
  have hLat : IsLatin (table (iota eF) ∩ box (Kbox eF)) :=
    (table_latin iota_injective).subset Finset.inter_subset_left
  -- (5) (RH*)
  have hRH := regular_table (Q := Bits (3 * e)) hQ (iota_injective (eF := eF)) hquasi hD
    (Kbox_subset he hF) (δs := c) (β := c / 4) hc4 (by positivity) le_rfl (by omega : 1 ≤ k)
    (by linarith) (by positivity) hε2 hE
  -- (6) (NR)
  have hNR : ∀ φ : Fin 3 → Bits (3 * e) → Option (Bits (3 * e)),
      (Rich (table (iota eF) ∩ box (Kbox eF)) φ (c / 24) : ℝ) ≤
        ((2 : ℝ) ^ (3 * e)) ^ (2 - cNR) := by
    intro φ
    rw [← hη]
    have e2 : (2 : ℝ) = P2 1 := by simp [P2]
    have hcc : cNR + 3 * cT * cNR ≤ η / 25 := by nlinarith
    refine few_rich (D := Fintype.card F - 1) (c := cNR) (c' := cNR + 3 * cT * cNR)
      iota_injective hcT hT1 (by omega) hquasi (sl2_classes (by omega))
      (ν := (2 : ℝ) ^ (3 * e)) (by rw [hQ]; push_cast; rfl)
      (by rw [← P2_nat]; exact Real.one_lt_rpow (by norm_num) (by linarith)) hGν2 hD hη0
      hcNR rfl ?_ ?_ ?_ ?_ Finset.inter_subset_left φ
    · rw [nu_rpow, hCc]
      have h1 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hcT
      calc cT ≤ (1 + 1 : ℝ) ^ cT := by linarith
        _ = P2 cT := by norm_num [P2]
        _ ≤ _ := P2_mono (by nlinarith)
    · rw [nu_rpow]
      calc (2 : ℝ) = P2 1 := e2
        _ ≤ _ := P2_mono (by nlinarith)
    · rw [nu_rpow, nu_rpow]
      calc 2 * P2 (((3 * e : ℕ) : ℝ) * (8 / 3)) = P2 (1 + ((3 * e : ℕ) : ℝ) * (8 / 3)) := by
            rw [P2_add, ← e2]
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
    · rw [nu_rpow]
      have e4 : (4 : ℝ) = P2 2 := by rw [P2]; norm_num
      rw [e4]; exact P2_mono (by nlinarith)
  -- (7) security
  exact reduction hQ hc4 hcNR0 (by rw [← hη]; linarith) hk10 hkc (card_Kbox he eF hGν2)
    Finset.inter_subset_right hLat (by positivity) hε1 hE (by gcongr) hRH hNR

end

/-- `ε(q) ≤ 2^{4-k}` for every `q ≤ 2^k`. -/
lemma error_le {k q : ℕ} (hq : q ≤ 2 ^ k) :
    (2 : ℝ) ^ (1 - (k : ℝ)) + 10 * q * (2 : ℝ) ^ (-(2 * k : ℝ)) ≤ (2 : ℝ) ^ (4 - (k : ℝ)) := by
  have hq' : (q : ℝ) ≤ P2 k := by rw [P2_nat]; exact_mod_cast hq
  have e1 : P2 (1 - k) = 2 * P2 (-k) := by
    rw [sub_eq_add_neg, P2_add]; congr 1; simp [P2]
  have e2 : P2 (4 - k) = 16 * P2 (-k) := by
    rw [sub_eq_add_neg, P2_add]; congr 1; norm_num [P2]
  have e3 : P2 k * P2 (-(2 * k)) = P2 (-k) := by rw [← P2_add]; congr 1; ring
  have h0 := P2_pos (-(k : ℝ))
  have h1 := P2_pos (-(2 * k : ℝ))
  change P2 (1 - k) + 10 * q * P2 (-(2 * k)) ≤ P2 (4 - k)
  rw [e1, e2]
  have : (q : ℝ) * P2 (-(2 * k)) ≤ P2 (-k) := by rw [← e3]; gcongr
  linarith

end Explicit

end Cnmc
