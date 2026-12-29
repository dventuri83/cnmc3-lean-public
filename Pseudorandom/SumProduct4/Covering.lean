/-
Part of the proof of (L1): the sum-product estimate over F_p^4 of
Chattopadhyay's thesis (2016), Theorem 11.2.10, following Bourgain,
"Mordell's exponential sum estimate revisited", JAMS 18 (2005), Section 2.

This file: Bourgain's Lemma 5 (a covering estimate in an additive group),
in the form of the display in its proof.
-/
import Mathlib

open Finset
open scoped Pointwise

namespace SumProduct4

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Bourgain (2005), Lemma 5, in the form of the display in its proof:
`|A₁ + A₂| |A₁ ∩ A₃| |A₂ ∩ A₃| ≤ |A₁ - A₁| |A₂ - A₂| |A₃ + A₃|`. -/
theorem card_add_mul_card_inter_mul_card_inter_le (A₁ A₂ A₃ : Finset G) :
    #(A₁ + A₂) * #(A₁ ∩ A₃) * #(A₂ ∩ A₃) ≤ #(A₁ - A₁) * #(A₂ - A₂) * #(A₃ + A₃) := by
  set C₁ := A₁ ∩ A₃
  set C₂ := A₂ ∩ A₃
  -- Ruzsa's triangle inequality, twice.
  have h₁ : #(A₁ + A₂) * #C₁ ≤ #(A₁ - C₁) * #(C₁ - A₂) :=
    ruzsa_triangle_inequality_add_sub_sub A₁ C₁ A₂
  have h₂ : #(C₁ - A₂) * #C₂ ≤ #(C₁ + C₂) * #(C₂ - A₂) :=
    ruzsa_triangle_inequality_sub_add_sub C₁ C₂ A₂
  -- Monotonicity.
  have m₁ : #(A₁ - C₁) ≤ #(A₁ - A₁) := card_le_card (sub_subset_sub_left inter_subset_left)
  have m₂ : #(C₂ - A₂) ≤ #(A₂ - A₂) := card_le_card (sub_subset_sub_right inter_subset_left)
  have m₃ : #(C₁ + C₂) ≤ #(A₃ + A₃) :=
    card_le_card (add_subset_add inter_subset_right inter_subset_right)
  calc #(A₁ + A₂) * #C₁ * #C₂ ≤ #(A₁ - C₁) * (#(C₁ - A₂) * #C₂) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h₁
    _ ≤ #(A₁ - A₁) * (#(A₃ + A₃) * #(A₂ - A₂)) :=
        Nat.mul_le_mul m₁ (h₂.trans (Nat.mul_le_mul m₃ m₂))
    _ = _ := by ring

end SumProduct4
