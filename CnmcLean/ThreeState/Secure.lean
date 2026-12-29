/-
# The good events imply security (Appendices D.3, D.4 and D.5)

`secure_of_good`: on the good events the code satisfies the hypotheses of the criterion
(Theorem 3.8); hence every `Γ_μ` is nonempty and the code is secure.
-/
import CnmcLean.ThreeState.Numerics

open Finset

set_option maxRecDepth 10000

namespace Cnmc

namespace ThreeState

variable {Q M : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]

/-! ### Consequences of the good events -/

section Det

variable {x l : ℝ} (hx : 4096 ≤ x) (hl : 6 * l ≤ x ^ 2) (hl0 : 0 ≤ l)
  (hQ : (Fintype.card Q : ℝ) = x ^ 128) (hM : (Fintype.card M : ℝ) = x)
  {Pres : Finset (Word 3 Q)} {lab : Word 3 Q → M} (G : Good x l Pres lab)

include hx hQ

/-- `|Γ| ≥ (1-δ)pm³ - Λ - r₂ ≥ r₀`, by (G1) for `Σ³`, (G2) and (N2). -/
lemma valid_large_of
    (G1 : |((Pres ∩ box (fun _ : Fin 3 => (univ : Finset Q))).card : ℝ) -
        (x ^ 144)⁻¹ * (box (fun _ : Fin 3 => (univ : Finset Q))).card| ≤
      (x ^ 4)⁻¹ * ((x ^ 144)⁻¹ * (box (fun _ : Fin 3 => (univ : Finset Q))).card) + pLam x)
    (G2 : ((Pres \ validSet Pres).card : ℝ) ≤ 3 * x ^ 226) :
    x ^ 240 / 2 ≤ ((validSet Pres).card : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h2 : (x ^ 144)⁻¹ * ((box (fun _ : Fin 3 => (univ : Finset Q))).card : ℝ) = x ^ 240 := by
    rw [card_box3, Finset.card_univ, hQ]; field_simp
  rw [h2] at G1
  have h3 : (Pres ∩ box (fun _ : Fin 3 => (univ : Finset Q))) = Pres := by
    ext c; simp [Fintype.mem_piFinset]
  rw [h3] at G1
  have h4 := (abs_le.1 G1).1
  have h5 : (Pres.card : ℝ) = ((validSet Pres).card : ℝ) + ((Pres \ validSet Pres).card : ℝ) := by
    rw [← Nat.cast_add, add_comm, Finset.card_sdiff_add_card_eq_card (validSet_subset Pres)]
  have h6 : (x ^ 4)⁻¹ * x ^ 240 = x ^ 236 := by
    rw [show x ^ 240 = x ^ 4 * x ^ 236 by rw [← pow_add], inv_mul_cancel_left₀ (by positivity)]
  rw [h6] at h4
  have h7 := num2 hx
  rw [sub_mul, one_mul, h6] at h7
  linarith

include G

lemma valid_large : x ^ 240 / 2 ≤ ((validSet Pres).card : ℝ) :=
  valid_large_of hx hQ (G.G1 _) G.G2

omit hQ in
/-- The first half of (12): if `X` is heavy, then `Pres(X) ≤ (1+2δ)p|X|`. -/
lemma heavy_le (X : Fin 3 → Finset Q) (hheavy : pVh x ≤ (box X).card) :
    ((Pres ∩ box X).card : ℝ) ≤ (1 + 2 * (x ^ 4)⁻¹) * (x ^ 144)⁻¹ * (box X).card := by
  have hx0 : 0 < x := by linarith
  have hG := (abs_le.1 (G.G1 X)).2
  have h2 : pLam x ≤ (x ^ 4)⁻¹ * ((x ^ 144)⁻¹ * ((box X).card : ℝ)) := by
    have h3 : (x ^ 4)⁻¹ * ((x ^ 144)⁻¹ * pVh x) = pLam x := by
      unfold pVh pNu; field_simp
    rw [← h3]; gcongr
  have h4 : (1 + 2 * (x ^ 4)⁻¹) * (x ^ 144)⁻¹ * ((box X).card : ℝ) =
      (x ^ 144)⁻¹ * ((box X).card : ℝ) +
        2 * ((x ^ 4)⁻¹ * ((x ^ 144)⁻¹ * ((box X).card : ℝ))) := by ring
  rw [h4]; linarith

omit hQ in
/-- The second half of (12): if `X` is light, then `Pres(X) ≤ (1+δ)ν^* + Λ ≤ 3ν^*`. -/
lemma light_le (X : Fin 3 → Finset Q) (hlt : ((box X).card : ℝ) < pVh x) :
    ((Pres ∩ box X).card : ℝ) ≤ 3 * pNu x := by
  have hx0 : 0 < x := by linarith
  have hν0 : 0 < pNu x := mul_pos (pLam_pos hx) (by positivity)
  have hG := (abs_le.1 (G.G1 X)).2
  set Y : ℝ := (x ^ 144)⁻¹ * ((box X).card : ℝ)
  have hX : Y ≤ pNu x := by
    have h2 : Y ≤ (x ^ 144)⁻¹ * pVh x := mul_le_mul_of_nonneg_left hlt.le (by positivity)
    have h3 : (x ^ 144)⁻¹ * pVh x = pNu x := by unfold pVh; field_simp
    linarith
  have ha1 : 2 * (x ^ 4)⁻¹ ≤ 1 := by
    simpa using inv_pow_le hx 0 4 (c := 2) (by norm_num)
  have ha0 : 0 < (x ^ 4)⁻¹ := by positivity
  -- `Λ = δν^*`
  have h4 : pLam x = (x ^ 4)⁻¹ * pNu x := by unfold pNu; field_simp
  have h5 : (x ^ 4)⁻¹ * Y ≤ (x ^ 4)⁻¹ * pNu x := mul_le_mul_of_nonneg_left hX ha0.le
  have h6 : 2 * (x ^ 4)⁻¹ * pNu x ≤ 1 * pNu x := mul_le_mul_of_nonneg_right ha1 hν0.le
  linarith

/-- Claim D.8 (sizes): if `|Γ ∩ B| ≥ τ|Γ|`, then `p|B| ≥ τ|Γ|/2` and
`|Γ ∩ B| ≥ (1-δ-δ₃)p|B|`. -/
lemma sizes (B : Fin 3 → Finset Q)
    (hB : (x ^ 8)⁻¹ * (validSet Pres).card ≤ (validSet Pres ∩ box B).card) :
    (x ^ 8)⁻¹ * (validSet Pres).card / 2 ≤ (x ^ 144)⁻¹ * (box B).card ∧
      (1 - ((x ^ 4)⁻¹ + pD3 x)) * (x ^ 144)⁻¹ * (box B).card ≤
        ((validSet Pres ∩ (box B)).card : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hV := valid_large hx hQ G
  set v : ℝ := ((validSet Pres).card : ℝ)
  set n : ℝ := ((validSet Pres ∩ (box B)).card : ℝ) with hn
  have hG1 := abs_le.1 (G.G1 B)
  set X : ℝ := (x ^ 144)⁻¹ * ((box B).card : ℝ)
  have hnP : n ≤ ((Pres ∩ box B).card : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_inter_right (validSet_subset _)))
  have hPn : ((Pres ∩ box B).card : ℝ) ≤ n + 3 * x ^ 226 := by
    have hsub : Pres ∩ box B ⊆ (validSet Pres ∩ (box B)) ∪ (Pres \ validSet Pres) := by
      intro c hc
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hc
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have h4 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h5 : ((Pres ∩ box B).card : ℝ) ≤ n + (Pres \ validSet Pres).card := by
      rw [hn]; exact_mod_cast h4
    linarith [G.G2]
  -- `p|B| ≥ τ|Γ|/2`, by (N3)
  have hXlow : (x ^ 8)⁻¹ * v / 2 ≤ X := by
    have h3 := num3 hx hV
    have h4 : (1 + (x ^ 4)⁻¹) * ((x ^ 8)⁻¹ * v / 2) ≤ (1 + (x ^ 4)⁻¹) * X := by
      linarith [hG1.2]
    exact le_of_mul_le_mul_left h4 (by positivity)
  refine ⟨hXlow, ?_⟩
  -- `Λ + r₂ = δ₃ τ r₀/2 ≤ δ₃ p|B|`
  have h7 : pLam x + 3 * x ^ 226 ≤ pD3 x * X := by
    have h8 : pLam x + 3 * x ^ 226 = pD3 x * ((x ^ 8)⁻¹ * (x ^ 240 / 2) / 2) := by
      unfold pD3; field_simp
    rw [h8]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hXlow) (pD3_nonneg hx)
    have : (x ^ 8)⁻¹ * (x ^ 240 / 2) ≤ (x ^ 8)⁻¹ * v := by gcongr
    linarith
  have h10 : (1 - ((x ^ 4)⁻¹ + pD3 x)) * (x ^ 144)⁻¹ * ((box B).card : ℝ) =
      X - (x ^ 4)⁻¹ * X - pD3 x * X := by simp only [X]; ring
  rw [h10]
  linarith [hG1.1]

include hl0

/-- Condition (LC) (Proposition D.11), with the `y_abs` of the paper: the light cell of fixed
points, the short light cells, and the long light cells. -/
lemma cond_LC (B : Fin 3 → Finset Q) (f : Tamper 3 Q) :
    (((codeOf Pres lab).lightSet (pVh x) B f).card : ℝ) ≤ pYabs x l := by
  classical
  have hx0 : 0 < x := by linarith
  have hCv : (codeOf Pres lab).valid = validSet Pres := codeOf_valid Pres lab
  -- the fixed points, if `B^same` is light
  let A₁ : Finset (Word 3 Q) :=
    if ((cbSame B f).card : ℝ) < pVh x then Pres ∩ cbSame B f else ∅
  let A₂ := (shortPts x B f).filter (fun q => q ∈ Pres ∧ f.apply q ∈ Pres)
  let A₃ := (validSet Pres ∩ box B).filter (fun q => f.apply q ∈ validSet Pres ∧
        ((cbTo B f (f.apply q)).card : ℝ) < pVh x ∧
        ¬ ∀ i, ((preSide B f i (f.apply q i)).card : ℝ) ≤ x ^ 64)
  have hsub : (codeOf Pres lab).lightSet (pVh x) B f ⊆ A₁ ∪ (A₂ ∪ A₃) := by
    intro q hq
    unfold Decoder.lightSet at hq
    rw [hCv] at hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    obtain ⟨hqV, hqS⟩ := Finset.mem_inter.1 hq1
    have hqB := hqS
    rcases hq2 with ⟨hfix, hlt⟩ | ⟨hfV, hne, hlt⟩
    · refine Finset.mem_union_left _ ?_
      simp only [A₁]
      rw [ite_eq_left hlt]
      refine Finset.mem_inter.2 ⟨validSet_subset _ hqV, Fintype.mem_piFinset.2 fun i => ?_⟩
      exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 hqB i, congrFun hfix i⟩
    · refine Finset.mem_union_right _ ?_
      by_cases hsm : ∀ i, ((preSide B f i (f.apply q i)).card : ℝ) ≤ x ^ 64
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨hqB, hne, hsm⟩, validSet_subset _ hqV, validSet_subset _ hfV⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hqV, hqB⟩,
          hfV, hlt, hsm⟩)
  have hL0 := pLam_pos hx
  have hν0 : 0 < pNu x := mul_pos hL0 (by positivity)
  have h1 : (A₁.card : ℝ) ≤ 3 * pNu x := by
    simp only [A₁]
    split_ifs with hlt
    · exact light_le hx G (fixSide B f) hlt
    · simp; positivity
  have h2 : (A₂.card : ℝ) ≤ pY3 x l := G.G3 B f
  have h3 : (A₃.card : ℝ) ≤ pZ x l := large_cells hx hl0 hQ G.G1' B f
  have h6 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h7 : (((codeOf Pres lab).lightSet (pVh x) B f).card : ℝ) ≤
      A₁.card + ((A₂.card : ℝ) + A₃.card) := by exact_mod_cast h6
  unfold pYabs
  linarith

include hM

/-- On the good events every `Γ_μ` is nonempty and the code is secure, for every number `q` of
queries (Appendix D.5; the good events do not depend on `q`). Here `u = m^{-1/384}`. -/
theorem secure_of_good (hl : 6 * l ≤ x ^ 2) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 16)
    (hxu : x * u ^ 3 = 1) :
    ∃ h : ∀ m, ((codeOf Pres lab).cls m).Nonempty, ∀ q : ℕ,
      ((codeOf Pres lab).code h).IsSecure .superStrong q (2 * u ^ 5 + 6 * q * u ^ 9) := by
  have hx0 : 0 < x := by linarith
  have hCv : (codeOf Pres lab).valid = validSet Pres := codeOf_valid Pres lab
  have hV := valid_large hx hQ G
  have hV0 : (0 : ℝ) < (validSet Pres).card := lt_of_lt_of_le (by positivity) hV
  have hN4 := num4 hx
  have hd0 : 0 < (x ^ 4)⁻¹ := by positivity
  have hc0 := pD3_nonneg hx
  have hν0 : 0 < pNu x := mul_pos (pLam_pos hx) (by positivity)
  have he0 : 0 ≤ (x ^ 144)⁻¹ * x ^ 128 / pNu x := by positivity
  have hy0 : 0 ≤ pYabs x l := by
    have h2 : 0 ≤ pY3 x l := by
      unfold pY3
      refine mul_nonneg (by norm_num) (le_max_of_le_left ?_)
      have := (pLam_pos hx).le
      unfold pR1; positivity
    have h3 : 0 ≤ pZ x l := by
      have := (pVh_pos hx).le
      unfold pZ; positivity
    unfold pYabs; positivity
  have hτ0 : 0 < (x ^ 8)⁻¹ := by positivity
  have hτ1 : 1 * (x ^ 8)⁻¹ ≤ 1 := by
    simpa using inv_pow_le hx 0 8 (c := 1) (by norm_num)
  have hx1 : 0 < pVh x := pVh_pos hx
  have hpv : (x ^ 144)⁻¹ * pVh x = pNu x := by unfold pVh; field_simp
  have hδ1 : 0 < 1 - ((x ^ 4)⁻¹ + pD3 x) := by linarith [hN4.1.1, hN4.1.2]
  have h8 := num8 hu hu1 hxu (le_refl 0)
  -- both `(y_abs+2)/(τ|Γ|)` and `y_abs/(τ|Γ|)` are at most `θ₂ ≤ 0.01 δ`, by (N6)
  have hθ₂ : (pYabs x l + 2) / ((x ^ 8)⁻¹ * ((validSet Pres).card : ℝ)) ≤ 0.01 * (x ^ 4)⁻¹ := by
    refine le_trans ?_ (num6 hx hl hl0)
    gcongr
  -- `θ₊ ≤ 3.2 δ`
  have hθ : (1 + 2 * (x ^ 4)⁻¹) / ((1 - ((x ^ 4)⁻¹ + pD3 x)) * (1 - x ^ 128 / pVh x)) - 1 +
      (pYabs x l + 2) / ((x ^ 8)⁻¹ * ((validSet Pres).card : ℝ)) ≤ 3.2 * (x ^ 4)⁻¹ := by
    have h1 := hN4.2.1
    have e1 : (x ^ 144)⁻¹ * x ^ 128 / pNu x = x ^ 128 / pVh x := by unfold pVh; field_simp
    rw [e1, sub_sub] at h1
    linarith
  -- `ε₀ ≤ 2.7 δ`
  have hε : ((2 + 1 / pVh x) * (4 / 3 * (x ^ 4)⁻¹) + 1 / ((x ^ 144)⁻¹ * pVh x)) /
        (1 - ((x ^ 4)⁻¹ + pD3 x)) + pYabs x l / ((x ^ 8)⁻¹ * ((validSet Pres).card : ℝ)) ≤
      2.7 * (x ^ 4)⁻¹ := by
    have h1 := hN4.2.2
    rw [sub_sub] at h1
    rw [hpv]
    have h2 : pYabs x l / ((x ^ 8)⁻¹ * ((validSet Pres).card : ℝ)) ≤
        (pYabs x l + 2) / ((x ^ 8)⁻¹ * ((validSet Pres).card : ℝ)) := by
      gcongr; linarith
    linarith
  obtain ⟨h, hsec⟩ := (codeOf Pres lab).criterion le_rfl
    (by
      have h1 : 2 ≤ x ^ 128 := by
        have := mul_pow_le hx 0 128 (c := 2) (by norm_num)
        norm_num at this; exact this
      rw [← hQ] at h1; exact_mod_cast h1)
    (by rw [hCv, ← Finset.card_pos]; exact_mod_cast hV0)
    (fun _ => univ) (fun c _ => Fintype.mem_piFinset.2 fun _ => mem_univ _)
    (τ := (x ^ 8)⁻¹) (vh := pVh x) (p := (x ^ 144)⁻¹) (δE := (x ^ 4)⁻¹ + pD3 x)
    (δU := 2 * (x ^ 4)⁻¹) (δb := 4 / 3 * (x ^ 4)⁻¹) (yabs := pYabs x l)
    hτ0 (by linarith)
    (by
      rw [hQ]
      have h1 : 1 * x ^ 128 ≤ x ^ (128 + 152) := mul_pow_le hx 128 152 (by norm_num)
      norm_num at h1
      have : 0 < x ^ 280 := by positivity
      linarith [pVh_ge hx])
    (by positivity) (by positivity) (by linarith) (by positivity) (by positivity) hy0
    (by
      -- `|ℳ| ε₀ < 1`
      rw [hM, hCv]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hε hx0.le) h8.1)
    (by
      -- (D)
      intro T hT q hq q' hq' heq
      rw [hCv] at hq hq'
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by rw [hT]; norm_num : 1 < T.card)
      exact latin Pres hq hq' hij (congrFun heq ⟨i, hi⟩) (congrFun heq ⟨j, hj⟩))
    (by
      -- (UH)
      intro X _ hheavy
      rw [hCv]
      exact (Nat.cast_le.2 (Finset.card_le_card
        (Finset.inter_subset_inter_right (validSet_subset _)))).trans (heavy_le hx G X hheavy))
    (by
      -- (E)
      intro B _ hB
      rw [hCv] at hB ⊢
      exact (sizes hx hQ G B hB).2)
    (by
      -- (BAL) is (G4)
      intro X _ hheavy
      rw [hCv, mul_assoc]
      exact G.G4 X hheavy)
    (by
      -- (LC)
      intro B _ _ f
      exact cond_LC hx hl0 hQ G B f)
  refine ⟨h, fun q μ₀ μ₁ hμ A => (hsec q μ₀ μ₁ hμ A).trans ?_⟩
  refine le_trans ?_ (num8 hu hu1 hxu (Nat.cast_nonneg q)).2
  rw [hCv, hQ, hM]
  have hρ : ((x ^ 8)⁻¹ : ℝ) ^ (1 / ((3 : ℕ) : ℝ)) = u ^ 8 := by
    have h1 : (x ^ 8)⁻¹ = (u ^ 8) ^ 3 := by
      rw [eq_inv_of_mul_eq_one_left hxu, inv_pow, inv_inv, ← pow_mul, ← pow_mul]
    rw [h1, ← Real.rpow_natCast (u ^ 8) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hρ]
  -- the error is increasing in `ε₀` and in `θ₊`
  exact error_mono hx0.le (by positivity) (by positivity) hε hθ (by positivity)
    (Nat.cast_nonneg q) h8.1

end Det

end ThreeState

end Cnmc
