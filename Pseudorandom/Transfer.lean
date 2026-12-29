-- Ported from lean-bourgain (Daniel Weber, Apache-2.0), https://github.com/Command-Master/lean-bourgain
import Mathlib
import Pseudorandom.Compat
import Pseudorandom.APAP.Prereqs.FourierTransform.Compact
import Pseudorandom.APAP.Prereqs.FourierTransform.Discrete
import Pseudorandom.APAP.Prereqs.LpNorm.Compact
import Pseudorandom.APAP.Prereqs.Inner.Hoelder.Compact
import Pseudorandom.APAP.Prereqs.Inner.Hoelder.Discrete
import Pseudorandom.APAP.Prereqs.Convolution.Discrete.Basic
import Pseudorandom.APAP.Prereqs.Convolution.Compact

set_option exponentiation.threshold 2000

open Finset BigOperators

variable {α β γ γ₂ G : Type*} [Fintype α] [DecidableEq β]

noncomputable def transfer [AddCommMonoid γ] (f : α → β) (g : α → γ) : (β → γ) :=
  (fun x => ∑ y ∈ univ.filter (fun y => f y = x), g y)

infixr:75 " # " => transfer

theorem transfer_add [AddCommMonoid γ] (f : α → β) (g h : α → γ) :
  f # (g + h) = f # g + f # h := by
  unfold transfer
  ext a
  simp [sum_add_distrib]

theorem comp_transfer [AddCommMonoid γ] [AddCommMonoid γ₂] [FunLike G γ γ₂] [AddMonoidHomClass G γ γ₂]
    (f : α → β) (g : α → γ) (h : G):
  h ∘ (f # g) = f # (h ∘ g) := by
  unfold transfer
  ext a
  simp

theorem equiv_transfer [AddCommMonoid γ]
    (f : α ≃ β) (g : α → γ) (x : β):
  (f # g) x = g (f.symm x) := by
  unfold transfer
  change ∑ y ∈ univ.filter (fun y => f y = x), g y = _
  convert_to ∑ y ∈ {f.symm x}, g y = _
  congr
  ext v
  constructor
  · intro o
    simp only [mem_filter, mem_univ, true_and] at o
    rw [← o]
    simp
  · intro o
    simp only [mem_singleton] at o
    simp [o]
  simp

theorem transfer_transfer [AddCommMonoid γ] [Fintype β] [DecidableEq γ₂]
    (f : α → β) (g : α → γ) (h : β → γ₂):
  h # (f # g) = (h ∘ f) # g := by
  unfold transfer
  ext a
  simp
  rw [Finset.sum_comm' (t' := univ.filter fun y => (h (f y)) = a) (s' := fun x => {f x})]
  simp
  aesop


theorem transfer_id (f : α → β) [DecidableEq α] [AddCommMonoid β]:
  id # f = f := by
  unfold transfer
  ext a
  simp [Finset.filter_eq']

theorem transfer_sub [SubtractionCommMonoid γ] (f : α → β) (g h : α → γ) :
  f # (g - h) = f # g - f # h := by
  unfold transfer
  ext a
  simp

theorem transfer_sum [Fintype β] [Semiring γ] (f : α → β) (g : α → γ) (h : β → γ):
  ∑ x, (f # g) x * h x = ∑ x, (g x) * (h (f x)) := by
  unfold transfer
  simp_rw [sum_mul]
  conv =>
    lhs
    rhs
    intro x
    tactic =>
      apply sum_congr
      rfl
      intro i hi
      simp only [filter_congr_decidable, mem_filter, mem_univ, true_and] at hi
      change _ = g i * h (f i)
      congr
      exact hi.symm
  rw [sum_fiberwise]

theorem transfer_expect [Fintype β] [Semiring γ] [Module NNRat γ] [Nonempty β] [Nonempty α]
   (f : α → β) (g : α → γ) (h : β → γ):
  𝔼 x, (f # g) x * h x = ((Fintype.card α) / (Fintype.card β) : NNRat) • 𝔼 x, (g x) * (h (f x)) := by
  rw [Finset.expect_univ, Finset.expect_univ, transfer_sum, smul_smul]
  congr 1
  have : (Fintype.card α : ℚ≥0) ≠ 0 := by simp
  field_simp

theorem transfer_ne_zero [AddCommMonoid γ] (f : α → β) (g : α → γ) (x : β)
    (h : (f # g) x ≠ 0) : ∃ i, x = f i := by
  contrapose h
  unfold transfer
  simp only [not_exists] at h
  convert Finset.sum_empty
  apply eq_empty_of_forall_notMem
  intro x1
  simp only [mem_filter, mem_univ, true_and]
  exact Ne.symm (h x1)
