-- Compatibility definitions for the port of lean-bourgain (Daniel Weber, Apache-2.0),
-- https://github.com/Command-Master/lean-bourgain. They restore the inner products of the
-- LeanAPAP version that lean-bourgain used, in terms of today's LeanAPAP and Mathlib.
import Mathlib
import Pseudorandom.APAP.Prereqs.FourierTransform.Compact
import Pseudorandom.APAP.Prereqs.Inner.Hoelder.Discrete
import Pseudorandom.APAP.Prereqs.Inner.Hoelder.Compact

open Finset Function
open scoped ComplexConjugate BigOperators

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- The inner product `∑ i, conj (f i) * g i` (old LeanAPAP name). -/
noncomputable abbrev l2Inner (f g : ι → 𝕜) : 𝕜 := ⟪f, g⟫_[𝕜]

/-- The inner product `𝔼 i, conj (f i) * g i` (old LeanAPAP name). -/
noncomputable abbrev nl2Inner (f g : ι → 𝕜) : 𝕜 := ⟪f, g⟫ₙ_[𝕜]

lemma l2Inner_eq_sum (f g : ι → 𝕜) : ⟪f, g⟫_[𝕜] = ∑ i, conj (f i) * g i := by
  simp [RCLike.wInner_one_eq_sum, RCLike.inner_apply, mul_comm]

lemma nl2Inner_eq_expect (f g : ι → 𝕜) : ⟪f, g⟫ₙ_[𝕜] = 𝔼 i, conj (f i) * g i := by
  simp [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply, mul_comm]

@[simp] lemma nl2Inner_const_left (a : 𝕜) (f : ι → 𝕜) :
    nl2Inner (const ι a) f = conj a * 𝔼 x, f x := by
  rw [nl2Inner, nl2Inner_eq_expect]
  simp only [const_apply, mul_expect]

lemma l2Inner_cft {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℂ) :
    l2Inner (cft f) (cft g) = nl2Inner f g := wInner_one_cft f g

lemma dft_eq_sum {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) (ψ : AddChar G ℂ) :
    dft f ψ = ∑ x, conj (ψ x) * f x := by
  rw [dft_apply, l2Inner_eq_sum]
