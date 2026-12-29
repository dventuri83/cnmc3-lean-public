/-
# The merging tree of [Li17, Step 3] (Claims 5.4 and 5.5 iterated)

The rows of level `j + 1` are merged from the rows of level `j` (`mergeRow`), using the
look-ahead outputs `r_{2j+1}, r_{2j+2}` (`y`-side) and `s_{j+1}` (`x`-side). Rows are indexed by
`ℕ`, so no index bound is needed: rows beyond the advice length are computed with the bit `0`.

Conditioning at level `j`: `C_j = (C₀, (r_i, r'_i)_{i < 2j+1})`; the past of the `x`-side is
`(s_i, s'_i)_{i < j+1}`. Both are stored with a fixed type by masking (`maskR`): the entries with
index at least the bound are a constant.

`tree_spec`: if every row of level `0` is close to uniform given `C₀`, and the row `h₀` also
given its tampered copy, and the look-ahead outputs are close to uniform given the earlier ones
(both chains), then the row `0` of level `ℓ` is close to uniform given its tampered copy and
`C_ℓ`, provided `h₀ < 2^ℓ`. This is [Li17, Claim 5.5] iterated `ℓ` times, with the error
recursion `E_{j+1} = 4 (e + 2^{-s}) M + 9 E_j + 6 δ`.
-/
import Pseudorandom.Li17.Merge

open Finset

namespace Prob

section Mask

variable {Ω ν : Type*}

/-- The first `k` entries of the sequence of pairs `(R i, R' i)`, padded with `(d, d)`. -/
def maskR (N : ℕ) (R R' : ℕ → Ω → ν) (d : ν) (k : ℕ) (ω : Ω) : Fin N → ν × ν :=
  fun i => if i.val < k then (R i ω, R' i ω) else (d, d)

/-- Keep the first `k` entries of a masked sequence. -/
def restrictM {N : ℕ} (d : ν) (k : ℕ) (m : Fin N → ν × ν) : Fin N → ν × ν :=
  fun i => if i.val < k then m i else (d, d)

lemma maskR_restrict {N : ℕ} {R R' : ℕ → Ω → ν} {d : ν} {k k' : ℕ} (h : k ≤ k') (ω : Ω) :
    maskR N R R' d k ω = restrictM d k (maskR N R R' d k' ω) := by
  funext i; simp only [maskR, restrictM]
  split_ifs <;> first | rfl | omega

lemma maskR_apply {N : ℕ} {R R' : ℕ → Ω → ν} {d : ν} {k i : ℕ} (hi : i < k) (hN : i < N)
    (ω : Ω) : maskR N R R' d k ω ⟨i, hN⟩ = (R i ω, R' i ω) := by
  unfold maskR; rw [if_pos hi]

/-- Extend a masked sequence by two entries. -/
def extend2 {N : ℕ} (d : ν) (k : ℕ) (m : Fin N → ν × ν) (x y : ν × ν) : Fin N → ν × ν :=
  fun i => if i.val < k then m i else if i.val = k then x else if i.val = k + 1 then y else (d, d)

lemma maskR_add2 {N : ℕ} {R R' : ℕ → Ω → ν} {d : ν} (k : ℕ) (ω : Ω) :
    maskR N R R' d (k + 2) ω = extend2 d k (maskR N R R' d k ω) (R k ω, R' k ω)
      (R (k + 1) ω, R' (k + 1) ω) := by
  funext i; simp only [maskR, extend2]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first | rfl | omega | (subst_vars; rfl) | skip
  all_goals first | (rw [h4]) | (rw [h5]) | (rw [h3]) | skip
  all_goals first | rfl | omega

/-- Extend a masked sequence by one entry. -/
def extend1 {N : ℕ} (d : ν) (k : ℕ) (m : Fin N → ν × ν) (x : ν × ν) : Fin N → ν × ν :=
  fun i => if i.val < k then m i else if i.val = k then x else (d, d)

lemma maskR_add1 {N : ℕ} {R R' : ℕ → Ω → ν} {d : ν} (k : ℕ) (ω : Ω) :
    maskR N R R' d (k + 1) ω = extend1 d k (maskR N R R' d k ω) (R k ω, R' k ω) := by
  funext i; simp only [maskR, extend1]
  split_ifs with h1 h2 h3 <;> first | rfl | omega | skip
  all_goals first | (rw [h3]) | skip
  all_goals first | rfl | omega

end Mask

section Defs

variable {Ω νV σ1 ρN νO νT νR νS : Type}

/-- The rows of the merging tree: level `0` is given, level `j + 1` merges rows `2i, 2i + 1`. -/
def rows (sl : νV → σ1) (Ew : νR → σ1 → ρN) (Eq : νV → ρN → νO) (Er : νR → νO → νT)
    (Es : νS → νT → νV) (V0 : ℕ → Ω → νV) (R : ℕ → Ω → νR) (S : ℕ → Ω → νS) :
    ℕ → ℕ → Ω → νV
  | 0, i => V0 i
  | j + 1, i => fun ω => mergeRow sl Ew Eq Er Es
      (rows sl Ew Eq Er Es V0 R S j (2 * i) ω) (rows sl Ew Eq Er Es V0 R S j (2 * i + 1) ω)
      (R (2 * j + 1) ω) (R (2 * j + 2) ω) (S (j + 1) ω)

/-- The error recursion of the tree. -/
def treeErr (E0 c δ : ℝ) : ℕ → ℝ
  | 0 => E0
  | j + 1 => c + 9 * treeErr E0 c δ j + 6 * δ

end Defs

variable {Ω α β ζ νV σ1 ρN νO νT νR νS : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ζ] [DecidableEq ζ]
  [Fintype νV] [DecidableEq νV] [Fintype σ1] [DecidableEq σ1] [Fintype ρN] [DecidableEq ρN]
  [Fintype νO] [DecidableEq νO] [Fintype νT] [DecidableEq νT] [Fintype νR] [DecidableEq νR]
  [Fintype νS] [DecidableEq νS] [Nonempty νV] [Nonempty σ1] [Nonempty ρN] [Nonempty νO]
  [Nonempty νT] [Nonempty νR] [Nonempty νS]

lemma side_maskR {A : Ω → α} {C : Ω → ζ} {N : ℕ} {R R' : ℕ → Ω → νR} (d : νR)
    (hR : ∀ k, Side A C (R k)) (hR' : ∀ k, Side A C (R' k)) (k : ℕ) :
    Side A C (maskR N R R' d k) := by
  have := Side.pi_ite (W := A) (C := C) (fun (i : Fin N) ω => (R i ω, R' i ω))
    (fun i : Fin N => i.val < k) (fun _ => (d, d)) fun i _ => (hR i).app2 Prod.mk (hR' i)
  exact this

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **The merging tree** ([Li17, Claim 5.5] iterated). -/
theorem tree_spec {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β} {C0 : Ω → ζ}
    (hM : Markov P A C0 B) {sl : νV → σ1}
    (hsl : ∀ r', ((univ.filter fun v => sl v = r').card : ℝ) * Fintype.card σ1 = Fintype.card νV)
    {Ew : νR → σ1 → ρN} {Eq : νV → ρN → νO} {Er : νR → νO → νT} {Es : νS → νT → νV}
    {e s δ nV nR nS mσ mN mO mT kw kq kr ks : ℝ} (he : 0 ≤ e)
    (hEw : IsSExt Ew kw e) (hEq : IsSExt Eq kq e) (hEr : IsSExt Er kr e) (hEs : IsSExt Es ks e)
    (hcV : (Fintype.card νV : ℝ) = 2 ^ nV) (hcR : (Fintype.card νR : ℝ) = 2 ^ nR)
    (hcS : (Fintype.card νS : ℝ) = 2 ^ nS) (hcσ : (Fintype.card σ1 : ℝ) ≤ 2 ^ mσ)
    (hcN : (Fintype.card ρN : ℝ) ≤ 2 ^ mN) (hcO : (Fintype.card νO : ℝ) ≤ 2 ^ mO)
    (hcT : (Fintype.card νT : ℝ) ≤ 2 ^ mT)
    (hkw : kw + s ≤ nR - 2 - mN) (hkq : kq + s ≤ nV - 2 - 2 * mσ - mO)
    (hkr : kr + s ≤ nR - 2 - mT) (hks : ks + s ≤ nS - 2 - nV)
    {ℓ N Ns : ℕ} (hN : 2 * ℓ + 1 ≤ N) (hNs : ℓ + 1 ≤ Ns) (dR : νR) (dS : νS)
    {R R' : ℕ → Ω → νR} (hRs : ∀ k, Side B C0 (R k)) (hRs' : ∀ k, Side B C0 (R' k))
    {S S' : ℕ → Ω → νS} (hSs : ∀ k, Side A C0 (S k)) (hSs' : ∀ k, Side A C0 (S' k))
    (hRc : ∀ k ≤ 2 * ℓ, dev P (R k) (fun ω => (C0 ω, maskR N R R' dR k ω)) ≤ δ)
    (hSc : ∀ k < ℓ, dev P (S (k + 1))
      (fun ω => ((C0 ω, maskR N R R' dR (2 * k + 3) ω), maskR Ns S S' dS (k + 1) ω)) ≤ δ)
    {V0 V0' : ℕ → Ω → νV}
    (hV0s : ∀ i, Side (maskR Ns S S' dS 1) (fun ω => (C0 ω, maskR N R R' dR 1 ω)) (V0 i))
    (hV0s' : ∀ i, Side (maskR Ns S S' dS 1) (fun ω => (C0 ω, maskR N R R' dR 1 ω)) (V0' i))
    {E0 : ℝ} (hV0 : ∀ i, dev P (V0 i) (fun ω => (C0 ω, maskR N R R' dR 1 ω)) ≤ E0)
    {h0 : ℕ} (hh0 : h0 < 2 ^ ℓ)
    (hV0g : dev P (V0 h0) (fun ω => ((C0 ω, maskR N R R' dR 1 ω), V0' h0 ω)) ≤ E0)
    (hsmall : ∀ j < ℓ, 4 * treeErr E0 (4 * (e + 2 ^ (-s)) * mass P) δ j + 4 * δ ≤ mass P) :
    dev P (rows sl Ew Eq Er Es V0 R S ℓ 0)
      (fun ω => ((C0 ω, maskR N R R' dR (2 * ℓ + 1) ω), rows sl Ew Eq Er Es V0' R' S' ℓ 0 ω)) ≤
      treeErr E0 (4 * (e + 2 ^ (-s)) * mass P) δ ℓ := by
  set c := 4 * (e + 2 ^ (-s)) * mass P with hc
  -- notation
  set Cm : ℕ → Ω → ζ × (Fin N → νR × νR) := fun k ω => (C0 ω, maskR N R R' dR k ω) with hCm
  set PAm : ℕ → Ω → Fin Ns → νS × νS := fun k => maskR Ns S S' dS k with hPAm
  have dCm : ∀ k, Det (Cm k) C0 := fun k => ⟨fun p => p.1, fun _ => rfl⟩
  have sMask : ∀ k, Side B C0 (maskR N R R' dR k) := side_maskR dR hRs hRs'
  have sPA : ∀ k, Side A C0 (PAm k) := side_maskR dS hSs hSs'
  have hMCm : ∀ k, Markov P A (Cm k) B := fun k => markov_addB hP hM (sMask k)
  -- the invariant
  have inv : ∀ j ≤ ℓ,
      (∀ i, Side (PAm (j + 1)) (Cm (2 * j + 1)) (rows sl Ew Eq Er Es V0 R S j i)) ∧
      (∀ i, Side (PAm (j + 1)) (Cm (2 * j + 1)) (rows sl Ew Eq Er Es V0' R' S' j i)) ∧
      (∀ i, dev P (rows sl Ew Eq Er Es V0 R S j i) (Cm (2 * j + 1)) ≤ treeErr E0 c δ j) ∧
      dev P (rows sl Ew Eq Er Es V0 R S j (h0 / 2 ^ j))
        (fun ω => (Cm (2 * j + 1) ω, rows sl Ew Eq Er Es V0' R' S' j (h0 / 2 ^ j) ω)) ≤
        treeErr E0 c δ j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun i => hV0s i, fun i => hV0s' i, fun i => hV0 i, ?_⟩
      show dev P (V0 (h0 / 2 ^ 0)) _ ≤ E0
      rw [pow_zero, Nat.div_one]; exact hV0g
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih1', ih2, ih3⟩ := ih (by omega)
      have hjN1 : 2 * j + 1 < N := by omega
      have hjN2 : 2 * j + 2 < N := by omega
      have hjS : j + 1 < Ns := by omega
      have dC := dCm (2 * j + 1)
      have hPA : Side A (Cm (2 * j + 1)) (PAm (j + 1)) := Side.refine dC (sPA _)
      have hR1s : Side B (Cm (2 * j + 1)) (R (2 * j + 1)) := Side.refine dC (hRs _)
      have hR1s' : Side B (Cm (2 * j + 1)) (R' (2 * j + 1)) := Side.refine dC (hRs' _)
      have hR2s : Side B (Cm (2 * j + 1)) (R (2 * j + 2)) := Side.refine dC (hRs _)
      have hR2s' : Side B (Cm (2 * j + 1)) (R' (2 * j + 2)) := Side.refine dC (hRs' _)
      have hSs1 : Side A (Cm (2 * j + 1)) (S (j + 1)) := Side.refine dC (hSs _)
      have hSs1' : Side A (Cm (2 * j + 1)) (S' (j + 1)) := Side.refine dC (hSs' _)
      have hR1 : dev P (R (2 * j + 1)) (Cm (2 * j + 1)) ≤ δ := hRc _ (by omega)
      have hR2 : dev P (R (2 * j + 2))
          (fun ω => (Cm (2 * j + 1) ω, (R (2 * j + 1) ω, R' (2 * j + 1) ω))) ≤ δ := by
        refine le_trans (dev_le_of_ae (fun p : ζ × (Fin N → νR × νR) =>
          ((p.1, restrictM dR (2 * j + 1) p.2), p.2 ⟨2 * j + 1, hjN1⟩)) fun ω _ => ?_) (hRc _ (by omega))
        show ((C0 ω, maskR N R R' dR (2 * j + 1) ω), (R (2 * j + 1) ω, R' (2 * j + 1) ω)) =
          ((C0 ω, restrictM dR (2 * j + 1) (maskR N R R' dR (2 * j + 2) ω)),
            maskR N R R' dR (2 * j + 2) ω ⟨2 * j + 1, hjN1⟩)
        rw [maskR_apply (by omega), ← maskR_restrict (by omega)]
      have hS1 : dev P (S (j + 1)) (fun ω => ((Cm (2 * j + 1) ω, ((R (2 * j + 1) ω,
          R' (2 * j + 1) ω), (R (2 * j + 2) ω, R' (2 * j + 2) ω))), PAm (j + 1) ω)) ≤ δ := by
        refine le_trans (dev_le_of_ae (fun p : (ζ × (Fin N → νR × νR)) × (Fin Ns → νS × νS) =>
          (((p.1.1, restrictM dR (2 * j + 1) p.1.2), (p.1.2 ⟨2 * j + 1, hjN1⟩,
            p.1.2 ⟨2 * j + 2, hjN2⟩)), p.2)) fun ω _ => ?_) (hSc j (by omega))
        show (((C0 ω, maskR N R R' dR (2 * j + 1) ω), ((R (2 * j + 1) ω, R' (2 * j + 1) ω),
            (R (2 * j + 2) ω, R' (2 * j + 2) ω))), maskR Ns S S' dS (j + 1) ω) =
          (((C0 ω, restrictM dR (2 * j + 1) (maskR N R R' dR (2 * j + 3) ω)),
            (maskR N R R' dR (2 * j + 3) ω ⟨2 * j + 1, hjN1⟩,
              maskR N R R' dR (2 * j + 3) ω ⟨2 * j + 2, hjN2⟩)), maskR Ns S S' dS (j + 1) ω)
        rw [maskR_apply (by omega), maskR_apply (by omega), ← maskR_restrict (by omega)]
      have hsm := hsmall j (by omega)
      -- the conditioning of level `j + 1` is a function of the merge conditioning
      have tr : ∀ (X : Ω → νV) (X' : Ω → νV) {γ : Type} [Fintype γ] [DecidableEq γ]
          (W : Ω → γ) (fo : γ → νV) (_ : ∀ ω, X' ω = fo (W ω)) (E : ℝ),
          dev P X (fun ω => ((Cm (2 * j + 1) ω, ((R (2 * j + 1) ω, R' (2 * j + 1) ω),
            (R (2 * j + 2) ω, R' (2 * j + 2) ω))), W ω)) ≤ E →
          dev P X (fun ω => (Cm (2 * (j + 1) + 1) ω, X' ω)) ≤ E := by
        intro X X' γ _ _ W fo hfo E h
        refine le_trans (dev_le_of_ae (fun p : (((ζ × (Fin N → νR × νR)) × ((νR × νR) ×
          (νR × νR))) × γ) => ((p.1.1.1, extend2 dR (2 * j + 1) p.1.1.2 p.1.2.1 p.1.2.2),
            fo p.2)) fun ω _ => ?_) h
        show ((C0 ω, maskR N R R' dR (2 * j + 1 + 2) ω), X' ω) = _
        rw [maskR_add2, hfo]
      have rs : ∀ i, rows sl Ew Eq Er Es V0 R S (j + 1) i = fun ω => mergeRow sl Ew Eq Er Es
          (rows sl Ew Eq Er Es V0 R S j (2 * i) ω) (rows sl Ew Eq Er Es V0 R S j (2 * i + 1) ω)
          (R (2 * j + 1) ω) (R (2 * j + 2) ω) (S (j + 1) ω) := fun _ => rfl
      have rs' : ∀ i, rows sl Ew Eq Er Es V0' R' S' (j + 1) i = fun ω => mergeRow sl Ew Eq Er Es
          (rows sl Ew Eq Er Es V0' R' S' j (2 * i) ω)
          (rows sl Ew Eq Er Es V0' R' S' j (2 * i + 1) ω)
          (R' (2 * j + 1) ω) (R' (2 * j + 2) ω) (S' (j + 1) ω) := fun _ => rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        obtain ⟨g1, hg1⟩ := ih1 (2 * i)
        obtain ⟨g2, hg2⟩ := ih1 (2 * i + 1)
        refine ⟨fun pa c => mergeRow sl Ew Eq Er Es
          (g1 (restrictM dS (j + 1) pa) (c.1, restrictM dR (2 * j + 1) c.2))
          (g2 (restrictM dS (j + 1) pa) (c.1, restrictM dR (2 * j + 1) c.2))
          (c.2 ⟨2 * j + 1, hjN1⟩).1 (c.2 ⟨2 * j + 2, hjN2⟩).1 (pa ⟨j + 1, hjS⟩).1,
          fun ω => ?_⟩
        show mergeRow sl Ew Eq Er Es (rows sl Ew Eq Er Es V0 R S j (2 * i) ω)
          (rows sl Ew Eq Er Es V0 R S j (2 * i + 1) ω) (R (2 * j + 1) ω) (R (2 * j + 2) ω)
          (S (j + 1) ω) = mergeRow sl Ew Eq Er Es
          (g1 (restrictM dS (j + 1) (maskR Ns S S' dS (j + 1 + 1) ω))
            (C0 ω, restrictM dR (2 * j + 1) (maskR N R R' dR (2 * j + 1 + 2) ω)))
          (g2 (restrictM dS (j + 1) (maskR Ns S S' dS (j + 1 + 1) ω))
            (C0 ω, restrictM dR (2 * j + 1) (maskR N R R' dR (2 * j + 1 + 2) ω)))
          (maskR N R R' dR (2 * j + 1 + 2) ω ⟨2 * j + 1, hjN1⟩).1
          (maskR N R R' dR (2 * j + 1 + 2) ω ⟨2 * j + 2, hjN2⟩).1
          (maskR Ns S S' dS (j + 1 + 1) ω ⟨j + 1, hjS⟩).1
        rw [hg1, hg2, ← maskR_restrict (by omega), ← maskR_restrict (by omega),
          maskR_apply (by omega), maskR_apply (by omega), maskR_apply (by omega)]
      · intro i
        obtain ⟨g1, hg1⟩ := ih1' (2 * i)
        obtain ⟨g2, hg2⟩ := ih1' (2 * i + 1)
        refine ⟨fun pa c => mergeRow sl Ew Eq Er Es
          (g1 (restrictM dS (j + 1) pa) (c.1, restrictM dR (2 * j + 1) c.2))
          (g2 (restrictM dS (j + 1) pa) (c.1, restrictM dR (2 * j + 1) c.2))
          (c.2 ⟨2 * j + 1, hjN1⟩).2 (c.2 ⟨2 * j + 2, hjN2⟩).2 (pa ⟨j + 1, hjS⟩).2,
          fun ω => ?_⟩
        show mergeRow sl Ew Eq Er Es (rows sl Ew Eq Er Es V0' R' S' j (2 * i) ω)
          (rows sl Ew Eq Er Es V0' R' S' j (2 * i + 1) ω) (R' (2 * j + 1) ω) (R' (2 * j + 2) ω)
          (S' (j + 1) ω) = mergeRow sl Ew Eq Er Es
          (g1 (restrictM dS (j + 1) (maskR Ns S S' dS (j + 1 + 1) ω))
            (C0 ω, restrictM dR (2 * j + 1) (maskR N R R' dR (2 * j + 1 + 2) ω)))
          (g2 (restrictM dS (j + 1) (maskR Ns S S' dS (j + 1 + 1) ω))
            (C0 ω, restrictM dR (2 * j + 1) (maskR N R R' dR (2 * j + 1 + 2) ω)))
          (maskR N R R' dR (2 * j + 1 + 2) ω ⟨2 * j + 1, hjN1⟩).2
          (maskR N R R' dR (2 * j + 1 + 2) ω ⟨2 * j + 2, hjN2⟩).2
          (maskR Ns S S' dS (j + 1 + 1) ω ⟨j + 1, hjS⟩).2
        rw [hg1, hg2, ← maskR_restrict (by omega), ← maskR_restrict (by omega),
          maskR_apply (by omega), maskR_apply (by omega), maskR_apply (by omega)]
      · -- every row: merge with constant tampered copies
        intro i
        obtain c0 : νV := Classical.arbitrary νV
        have hc0 : Side (PAm (j + 1)) (Cm (2 * j + 1)) (fun _ : Ω => c0) :=
          ⟨fun _ _ => c0, fun _ => rfl⟩
        have hg : dev P (rows sl Ew Eq Er Es V0 R S j (2 * i))
            (fun ω => (Cm (2 * j + 1) ω, c0)) ≤ treeErr E0 c δ j :=
          (dev_le_of_ae (fun z => (z, c0)) fun _ _ => rfl).trans (ih2 _)
        have key := merge_good1 hP (hMCm (2 * j + 1)) hsl hPA (ih1 (2 * i)) (ih1 (2 * i + 1))
          hc0 hc0 hR1s hR1s' hR2s hR2s' hSs1 hSs1' he hEw hEq hEr hEs hcV hcR hcS hcσ hcN hcO
          hcT hkw hkq hkr hks hg (ih2 _) hR1 hR2 hS1 hsm
        rw [rs]
        refine le_trans (dev_le_of_ae (fun p : ((ζ × (Fin N → νR × νR)) × ((νR × νR) ×
          (νR × νR))) × νV => (p.1.1.1, extend2 dR (2 * j + 1) p.1.1.2 p.1.2.1 p.1.2.2))
          fun ω _ => ?_) key
        show (C0 ω, maskR N R R' dR (2 * j + 1 + 2) ω) = _
        rw [maskR_add2]
      · -- the good row
        have hgd : h0 / 2 ^ (j + 1) = h0 / 2 ^ j / 2 := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        rw [hgd, rs, rs']
        refine tr _ _ _ id (fun _ => rfl) _ ?_
        rcases Nat.even_or_odd' (h0 / 2 ^ j) with ⟨g, hg | hg⟩
        · have e2 : h0 / 2 ^ j / 2 = g := by omega
          rw [e2]; rw [hg] at ih3
          exact merge_good1 hP (hMCm (2 * j + 1)) hsl hPA (ih1 _) (ih1 _) (ih1' _) (ih1' _)
            hR1s hR1s' hR2s hR2s' hSs1 hSs1' he hEw hEq hEr hEs hcV hcR hcS hcσ hcN hcO
            hcT hkw hkq hkr hks ih3 (ih2 _) hR1 hR2 hS1 hsm
        · have e2 : h0 / 2 ^ j / 2 = g := by omega
          rw [e2]; rw [hg] at ih3
          exact merge_good2 hP (hMCm (2 * j + 1)) hsl hPA (ih1 _) (ih1 _) (ih1' _) (ih1' _)
            hR1s hR1s' hR2s hR2s' hSs1 hSs1' he hEw hEq hEr hEs hcV hcR hcS hcσ hcN hcO
            hcT hkw hkq hkr hks (ih2 _) ih3 hR1 hR2 hS1 hsm
  obtain ⟨-, -, -, h⟩ := inv ℓ le_rfl
  have e0 : h0 / 2 ^ ℓ = 0 := Nat.div_eq_of_lt hh0
  rw [e0] at h
  exact h

end Prob
