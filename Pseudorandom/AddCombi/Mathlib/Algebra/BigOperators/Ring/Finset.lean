-- Vendored from add-combi (leanprover-community; Apache-2.0), https://github.com/leanprover-community/add-combi, commit e9e0a67
module

public import Pseudorandom.AddCombi.Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Indicator

public section

namespace Finset
variable {α R : Type*} [Fintype α] [Semiring R]

@[simp] lemma sum_indicator_one (s : Finset α) : ∑ x, 𝟭_[(s : Set α), R] x = #s := by
  classical simp [Set.indicator_apply]

lemma card_eq_sum_indicator_one (s : Finset α) : #s = ∑ x, 𝟭_[(s : Set α)] x :=
  (sum_indicator_one _).symm

end Finset
