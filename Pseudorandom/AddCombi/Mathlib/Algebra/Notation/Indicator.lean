-- Vendored from add-combi (leanprover-community; Apache-2.0), https://github.com/leanprover-community/add-combi, commit e9e0a67
module

public import Mathlib.Algebra.Notation.Indicator

public section

scoped[Indicator] notation3 "𝟭_[" s ", " R "]" => Set.indicator s fun _ ↦ (1 : R)

open scoped Indicator

scoped[Indicator] notation3 "𝟭_[" s "]" => 𝟭_[s, _]
