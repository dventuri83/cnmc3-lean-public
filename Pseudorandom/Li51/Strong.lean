/-
# From product weights to `IsStrongCB`

The sum in `IsStrongCB` (paper (L1), `CnmcLean/Explicit/Cited.lean`) is the distance from uniform
of `cb(X, Y, α)` given `(cb(X', Y', α'), (Y, Y'))` under the product weights
`P(x, y) = PX(x)·PY(y)` (`isStrongCB_sum_eq_dev`). The marginal bounds give the min-entropy of
`X` and `Y`, and the two sides are independent.
-/
import Pseudorandom.Li51.Tools
import CnmcLean.Explicit.Cited

open Finset Cnmc Cnmc.Explicit

namespace Prob

variable {Bt Adv V : Type} [Fintype Bt] [DecidableEq Bt] [Fintype V] [DecidableEq V]

/-- The product weights. -/
def prodW (PX PY : FinDist (Bt × Bt)) : (Bt × Bt) × (Bt × Bt) → ℝ :=
  fun ω => PX.prob ω.1 * PY.prob ω.2

lemma prodW_nonneg (PX PY : FinDist (Bt × Bt)) (ω : (Bt × Bt) × (Bt × Bt)) :
    0 ≤ prodW PX PY ω := mul_nonneg (PX.nonneg _) (PY.nonneg _)

lemma mass_prodW (PX PY : FinDist (Bt × Bt)) : mass (prodW PX PY) = 1 := by
  unfold mass prodW
  rw [Fintype.sum_prod_type]; simp_rw [← mul_sum]; rw [← sum_mul, PX.sum_one, PY.sum_one, one_mul]

lemma law_prodW_fst (PX PY : FinDist (Bt × Bt)) (a : Bt × Bt) :
    law (prodW PX PY) (fun ω => ω.1) a = PX.prob a := by
  unfold law prodW
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single a]
  · simp only [if_true]; rw [← mul_sum, PY.sum_one, mul_one]
  · intro b _ hb; simp [hb]
  · simp

lemma law_prodW_snd (PX PY : FinDist (Bt × Bt)) (b : Bt × Bt) :
    law (prodW PX PY) (fun ω => ω.2) b = PY.prob b := by
  unfold law prodW
  rw [Fintype.sum_prod_type]
  simp_rw [sum_ite_eq']
  simp only [mem_univ, if_true]
  rw [← sum_mul, PX.sum_one, one_mul]

lemma indep_prodW (PX PY : FinDist (Bt × Bt)) :
    Indep (prodW PX PY) (fun ω => ω.1) (fun ω => ω.2) := by
  intro a b
  rw [law_prodW_fst, law_prodW_snd, mass_prodW, mul_one]
  unfold law prodW
  rw [Fintype.sum_prod_type, sum_eq_single a]
  · rw [sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · simp
  · intro a' _ ha'; simp [ha']
  · simp

lemma minEnt_prodW_fst (PX PY : FinDist (Bt × Bt)) {k : ℝ}
    (hk : ∀ b, ∑ b', PX.prob (b, b') ≤ (2 : ℝ) ^ (-k)) :
    MinEnt (prodW PX PY) (fun ω => ω.1.1) k := by
  intro x
  rw [mass_prodW, mul_one]
  have : law (prodW PX PY) (fun ω => ω.1.1) x = ∑ x', PX.prob (x, x') := by
    rw [show (fun ω : (Bt × Bt) × (Bt × Bt) => ω.1.1) = fun ω => (fun a : Bt × Bt => a.1) ω.1
      from rfl, law_comp]
    simp_rw [law_prodW_fst]
    rw [Fintype.sum_prod_type]
    rw [sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [this]; exact hk x

lemma minEnt_prodW_snd (PX PY : FinDist (Bt × Bt)) {k : ℝ}
    (hk : ∀ b, ∑ b', PY.prob (b, b') ≤ (2 : ℝ) ^ (-k)) :
    MinEnt (prodW PX PY) (fun ω => ω.2.1) k := by
  intro x
  rw [mass_prodW, mul_one]
  have : law (prodW PX PY) (fun ω => ω.2.1) x = ∑ x', PY.prob (x, x') := by
    rw [show (fun ω : (Bt × Bt) × (Bt × Bt) => ω.2.1) = fun ω => (fun a : Bt × Bt => a.1) ω.2
      from rfl, law_comp]
    simp_rw [law_prodW_snd]
    rw [Fintype.sum_prod_type]
    rw [sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [this]; exact hk x

/-- The sum of `IsStrongCB` is a distance from uniform. -/
lemma isStrongCB_sum_eq_dev (cb : Bt → Bt → Adv → V) (PX PY : FinDist (Bt × Bt)) (α α' : Adv) :
    (1 / 2) * ∑ y : Bt × Bt, ∑ v, ∑ v',
        |(∑ x : Bt × Bt, if cb x.1 y.1 α = v ∧ cb x.2 y.2 α' = v' then PX.prob x * PY.prob y
            else 0) -
          1 / (Fintype.card V : ℝ) *
            ∑ x : Bt × Bt, if cb x.2 y.2 α' = v' then PX.prob x * PY.prob y else 0| =
      dev (prodW PX PY) (fun ω => cb ω.1.1 ω.2.1 α)
        (fun ω => (cb ω.1.2 ω.2.2 α', ω.2)) := by
  unfold dev
  congr 1
  have e1 : ∀ v v' y, law (prodW PX PY) (fun ω => (cb ω.1.1 ω.2.1 α, (cb ω.1.2 ω.2.2 α', ω.2)))
      (v, (v', y)) =
      ∑ x : Bt × Bt, if cb x.1 y.1 α = v ∧ cb x.2 y.2 α' = v' then PX.prob x * PY.prob y else 0 := by
    intro v v' y
    unfold law prodW
    rw [Fintype.sum_prod_type, sum_comm]
    rw [sum_eq_single y]
    · refine sum_congr rfl fun x _ => ?_
      by_cases h1 : cb x.1 y.1 α = v <;> by_cases h2 : cb x.2 y.2 α' = v' <;> simp [h1, h2]
    · intro b _ hb; refine sum_eq_zero fun x _ => ?_; simp [hb]
    · simp
  have e2 : ∀ v' y, law (prodW PX PY) (fun ω => (cb ω.1.2 ω.2.2 α', ω.2)) (v', y) =
      ∑ x : Bt × Bt, if cb x.2 y.2 α' = v' then PX.prob x * PY.prob y else 0 := by
    intro v' y
    unfold law prodW
    rw [Fintype.sum_prod_type, sum_comm]
    rw [sum_eq_single y]
    · refine sum_congr rfl fun x _ => ?_
      by_cases h2 : cb x.2 y.2 α' = v' <;> simp [h2]
    · intro b _ hb; refine sum_eq_zero fun x _ => ?_; simp [hb]
    · simp
  symm
  rw [sum_congr rfl fun v _ => Fintype.sum_prod_type _]
  simp only [e1, e2]
  rw [show (∑ v : V, ∑ v' : V, ∑ y : Bt × Bt, _) = ∑ v : V, ∑ y : Bt × Bt, ∑ v' : V, _ from
    sum_congr rfl fun v _ => sum_comm, sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
  rw [div_eq_inv_mul, one_div]

end Prob
