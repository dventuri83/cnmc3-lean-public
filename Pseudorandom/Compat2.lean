-- Compatibility definitions for the port of lean-bourgain (Daniel Weber, Apache-2.0),
-- https://github.com/Command-Master/lean-bourgain. They restore names of the Mathlib and
-- LeanAPAP versions that lean-bourgain used, in terms of today's Mathlib.
import Mathlib

open Complex Real

namespace AddChar
variable {A M : Type*} [AddMonoid A] [Monoid M]

/-- A character is nontrivial if it takes a value other than `1`. -/
def IsNontrivial (ψ : AddChar A M) : Prop := ∃ a, ψ a ≠ 1

lemma isNontrivial_iff_ne_trivial (ψ : AddChar A M) : IsNontrivial ψ ↔ ψ ≠ 0 :=
  ne_zero_iff.symm

end AddChar

namespace Circle

/-- The character `r ↦ exp (2 π i r)` of `ℝ`. -/
noncomputable def e : AddChar ℝ Circle where
  toFun r := Circle.exp (2 * π * r)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [mul_add, Circle.exp_add]

@[simp, norm_cast] lemma coe_e (r : ℝ) :
    ((e r : Circle) : ℂ) = Complex.exp ((2 * π * r : ℝ) * Complex.I) := by
  simp [e, Circle.coe_exp]

end Circle

/-- `Complex.abs` was removed from Mathlib in favour of the norm. -/
noncomputable abbrev Complex.abs (z : ℂ) : ℝ := ‖z‖

lemma Complex.norm_eq_abs (z : ℂ) : ‖z‖ = Complex.abs z := rfl

lemma Complex.abs_eq_sqrt_sq_add_sq (z : ℂ) : Complex.abs z = Real.sqrt (z.re ^ 2 + z.im ^ 2) :=
  Complex.norm_eq_sqrt_sq_add_sq z

@[simp] lemma Complex.abs_ofReal (r : ℝ) : Complex.abs r = |r| := by simp [Complex.abs]

@[simp] lemma Complex.abs_natCast (n : ℕ) : Complex.abs n = n := by simp [Complex.abs]

lemma AddChar.zmod_apply (n : ℕ) [NeZero n] (x y : ℤ) :
    AddChar.zmod n (x : ZMod n) (y : ZMod n) = Circle.e (x * y / n) := by
  rw [AddChar.zmod_intCast]; rfl

lemma Circle.e_intCast (k : ℤ) : Circle.e k = 1 := Circle.exp_two_pi_mul_int k

@[simp] lemma Circle.e_fract (r : ℝ) : Circle.e (Int.fract r) = Circle.e r := by
  rw [Int.fract, sub_eq_add_neg, AddChar.map_add_eq_mul, ← Int.cast_neg, Circle.e_intCast, mul_one]
