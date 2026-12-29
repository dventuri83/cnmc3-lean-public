/-
Compatibility lemmas for the port of lean-bourgain (Daniel Weber, Apache-2.0,
https://github.com/Command-Master/lean-bourgain) to Mathlib v4.37.1: statements that the
original code used and that Mathlib has since removed or renamed.
-/
import Mathlib

open scoped Pointwise

/-- A bookkeeping identity for real powers, used to replace numeric `ring_nf` steps of the
original code that no longer normalise in the same way. -/
theorem rpow_identity {x : ℝ} (hx : 0 < x) {c d C u a b : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hC : C = c * d ^ 4) (hu : u = b - 4 * a) :
    x ^ u = c⁻¹ * ((d * x ^ a) ^ 4)⁻¹ * (C * x ^ b) := by
  subst hC hu
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le, Real.rpow_sub hx]
  have h1 : (0 : ℝ) < x ^ b := Real.rpow_pos_of_pos hx b
  have h2 : (0 : ℝ) < x ^ (a * (4 : ℕ)) := Real.rpow_pos_of_pos hx _
  push_cast at h2 ⊢
  rw [mul_comm 4 a]
  field_simp

/-- Old Mathlib's `PNat.one_le`. -/
@[simp] theorem PNat.one_le (n : ℕ+) : (1 : ℕ+) ≤ n := n.2

/-- Old Mathlib's `nnratCast_smul_eq_nnqsmul`. -/
theorem nnratCast_smul_eq_nnqsmul {E : Type*} (R : Type*) [AddCommMonoid E] [DivisionSemiring R]
    [Module R E] [Module ℚ≥0 E] (r : ℚ≥0) (x : E) : (r : R) • x = r • x :=
  by rw [nnratCast_smul_eq R ℚ≥0 r x, NNRat.cast_id]

namespace Finset

variable {α : Type*} [DecidableEq α] [AddCommGroup α]

/-- Ruzsa's covering lemma in the form used by lean-bourgain (old Mathlib's
`Finset.exists_subset_add_sub`). -/
theorem exists_subset_add_sub (s : Finset α) {t : Finset α} (ht : t.Nonempty) :
    ∃ u : Finset α, u.card * t.card ≤ (s + t).card ∧ s ⊆ u + t - t := by
  have htc : (0 : ℝ) < t.card := by exact_mod_cast ht.card_pos
  obtain ⟨F, -, hF, hsub⟩ := ruzsa_covering_add (K := ((s + t).card : ℝ) / t.card) ht
    (by rw [div_mul_cancel₀ _ htc.ne'])
  refine ⟨F, ?_, by rwa [add_sub_assoc]⟩
  have : (F.card : ℝ) * t.card ≤ (s + t).card := by rwa [le_div_iff₀ htc] at hF
  exact_mod_cast this

/-- Old Mathlib's `Finset.card_congr`, with its argument order. -/
theorem card_congr {β γ : Type*} {s : Finset β} {t : Finset γ} (f : ∀ a ∈ s, γ)
    (h₁ : ∀ a ha, f a ha ∈ t) (h₂ : ∀ a b ha hb, f a ha = f b hb → a = b)
    (h₃ : ∀ b ∈ t, ∃ a ha, f a ha = b) : s.card = t.card :=
  card_bij f h₁ (fun a ha b hb => h₂ a b ha hb) h₃

end Finset

/-! The Lp norms of today's LeanAPAP need a measurable space on the domain. The old
LeanAPAP used by lean-bourgain had none: the norms were defined by finite sums. In the
ported files we give every type the discrete measurable space `⊤` with high priority,
through scoped instances, so that all norms in these files use the same measurable space
(products, for example, would otherwise get the product measurable space). -/
namespace Pseudorandom

scoped instance (priority := high) instMeasurableSpaceTop {α : Type*} : MeasurableSpace α := ⊤

scoped instance (priority := high) instDiscreteMeasurableSpaceTop {α : Type*} :
    @DiscreteMeasurableSpace α ⊤ := @DiscreteMeasurableSpace.mk α ⊤ (fun _ => trivial)

end Pseudorandom
