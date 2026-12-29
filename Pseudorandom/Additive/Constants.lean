-- Ported from lean-bourgain (Daniel Weber, Apache-2.0), https://github.com/Command-Master/lean-bourgain
import Mathlib
import Pseudorandom.Compat

set_option exponentiation.threshold 2000
open scoped Combinatorics.Additive


noncomputable def full_C₂ (β : ℝ) : ℕ := 374 ^ ⌈Real.logb (3/2 : ℝ) (1 / β)⌉₊

noncomputable def full_C (β : ℝ) : ℕ := (full_C₂ β) * 9
