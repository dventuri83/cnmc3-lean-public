/-
# Definition 2.6 and its form with real-valued mass functions

`Paper.IsNMExt` (Section2.lean) is Definition 2.6 as in the paper. The proofs of Appendix C use
`IsNMExt` (Extractor.lean), which is stated with real-valued mass functions and explicit sums. The two
definitions are equivalent.
-/
import CnmcLean.Explicit.PaperLayout

open Finset

namespace Cnmc

namespace Explicit

/-- The mass function of a `PMF`. -/
noncomputable def FinDist.ofPMF {α : Type} [Fintype α] (X : PMF α) : FinDist α where
  prob a := (X a).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by
    rw [← ENNReal.toReal_sum (fun a _ => X.apply_ne_top a), ← tsum_fintype (L := .unconditional _),
      X.tsum_coe, ENNReal.toReal_one]

/-- The `PMF` with a given mass function. -/
noncomputable def FinDist.toPMF {α : Type} [Fintype α] (X : FinDist α) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (X.prob a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => X.nonneg a), X.sum_one, ENNReal.ofReal_one])

lemma FinDist.toPMF_toReal {α : Type} [Fintype α] (X : FinDist α) (a : α) :
    (X.toPMF a).toReal = X.prob a := by
  simp only [toPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (X.nonneg a)

lemma bind_toReal {α β : Type} [Fintype α] (X : PMF α) (κ : α → PMF β) (b : β) :
    ((X.bind κ) b).toReal = ∑ a, (X a).toReal * (κ a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
    (fun a _ => ENNReal.mul_ne_top (X.apply_ne_top a) ((κ a).apply_ne_top b))]
  exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul

lemma pure_toReal {β : Type} [DecidableEq β] (c b : β) :
    ((PMF.pure c : PMF β) b).toReal = if c = b then 1 else 0 := by
  rw [PMF.pure_apply]
  by_cases h : c = b
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The statistical distance of Definition 2.6 as an explicit sum. -/
lemma nm_SD {n l : ℕ} (Ext : Bits n → Bits n → Bits l) (X Y : PMF (Bits n))
    (g h : Bits n → Bits n) :
    Paper.SD (do let x ← X; let y ← Y; return (Ext x y, Ext (g x) (h y)))
        (do let x ← X; let y ← Y; let u ← Paper.unif Finset.univ Finset.univ_nonempty
            return (u, Ext (g x) (h y))) =
      (1 / 2) * ∑ a : Bits l, ∑ b : Bits l,
        |pr2 (FinDist.ofPMF X) (FinDist.ofPMF Y) (fun x y => Ext x y = a ∧ Ext (g x) (h y) = b) -
          1 / (Fintype.card (Bits l) : ℝ) *
            pr2 (FinDist.ofPMF X) (FinDist.ofPMF Y) (fun x y => Ext (g x) (h y) = b)| := by
  unfold Paper.SD
  rw [tsum_fintype, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  change ((X.bind fun x => Y.bind fun y => PMF.pure (Ext x y, Ext (g x) (h y))) (a, b)).toReal -
    ((X.bind fun x => Y.bind fun y => (Paper.unif univ univ_nonempty).bind fun u =>
      PMF.pure (u, Ext (g x) (h y))) (a, b)).toReal = _
  simp only [bind_toReal, pure_toReal, Paper.unif_toReal, pr2, FinDist.ofPMF, Prod.mk.injEq,
    Finset.mem_univ, ite_true, Finset.card_univ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hb : Ext (g x) (h y) = b
    · simp only [hb, and_true, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ]
      ring
    · simp [hb]

/-- The two forms of Definition 2.6 are equivalent. -/
theorem isNMExt_iff_paper {n l : ℕ} (Ext : Bits n → Bits n → Bits l) (k ε : ℝ) :
    IsNMExt Ext k ε ↔ Paper.IsNMExt Ext k ε := by
  constructor
  · intro hE X Y hX hY g h hgh
    rw [nm_SD]
    exact hE (FinDist.ofPMF X) (FinDist.ofPMF Y) hX hY g h hgh
  · intro hE X Y hX hY g h hgh
    have h1 := hE X.toPMF Y.toPMF (fun x => by rw [X.toPMF_toReal]; exact hX x)
      (fun x => by rw [Y.toPMF_toReal]; exact hY x) g h hgh
    rw [nm_SD] at h1
    simpa only [pr2, FinDist.ofPMF, FinDist.toPMF_toReal] using h1

end Explicit

end Cnmc
