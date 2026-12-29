/-
# The random partial Latin square (Section 5, Construction 5.1, Theorem 5.2)
-/
import CnmcLean.Skeleton.Criterion
import CnmcLean.ThreeState.RandomSet

open Finset

namespace Cnmc

namespace ThreeState

variable {Q M : Type} [Fintype Q] [DecidableEq Q]

/-- `q` and `q'` agree in at least two coordinates. -/
def AgreeTwo (q q' : Word 3 Q) : Prop := ∃ i j : Fin 3, i ≠ j ∧ q i = q' i ∧ q j = q' j

instance (q q' : Word 3 Q) : Decidable (AgreeTwo q q') := by
  unfold AgreeTwo; infer_instance

/-- `Γ := {q ∈ Pres : no q' ∈ Pres ∖ {q} agrees with q in two coordinates}`. -/
def validSet (Pres : Finset (Word 3 Q)) : Finset (Word 3 Q) :=
  Pres.filter (fun q => ∀ q' ∈ Pres, q' ≠ q → ¬ AgreeTwo q q')

/-- `Dec(q) := lab(q)` on `Γ`, `⊥` off `Γ`. -/
def dec (Pres : Finset (Word 3 Q)) (lab : Word 3 Q → M) (q : Word 3 Q) : Option M :=
  if q ∈ validSet Pres then some (lab q) else none

/-- Probability of `Pres` when each point is kept independently with probability `p`. -/
noncomputable def presWeight (p : ℝ) (Pres : Finset (Word 3 Q)) : ℝ :=
  p ^ Pres.card * (1 - p) ^ (Fintype.card (Word 3 Q) - Pres.card)

open scoped Classical in
/-- `Pr_{(Pres, lab)}[good Pres lab]`, with `Pres` `p`-random and `lab` uniform and
independent of `Pres`. -/
noncomputable def prob [Fintype M] (p : ℝ) (good : Finset (Word 3 Q) → (Word 3 Q → M) → Prop) :
    ℝ :=
  ∑ Pres : Finset (Word 3 Q), ∑ lab : Word 3 Q → M,
    if good Pres lab then
      presWeight p Pres / (Fintype.card M : ℝ) ^ Fintype.card (Word 3 Q)
    else 0

/-- Sanity check on the probability model: the weights sum to `1`. -/
theorem prob_true [Fintype M] [Nonempty M] {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (Q := Q) (M := M) p (fun _ _ => True) = 1 := by
  have _ := hp
  have _ := hp1
  have hK : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hlab : (Fintype.card (Word 3 Q → M) : ℝ) =
      (Fintype.card M : ℝ) ^ Fintype.card (Word 3 Q) := by
    rw [Fintype.card_fun]; push_cast; rfl
  have h1 : ∀ A : Finset (Word 3 Q), (∑ _lab : Word 3 Q → M,
      presWeight p A / (Fintype.card M : ℝ) ^ Fintype.card (Word 3 Q)) = wt p A := by
    intro A
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hlab]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hK)
  simp only [prob, ite_true]
  rw [Finset.sum_congr rfl fun A _ => h1 A]
  exact sum_wt p

end ThreeState

end Cnmc
