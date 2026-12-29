/-
# A probability toolkit for the proof of [Li23, Lemma 5.1]

Random variables are functions on a finite probability space `Ω` with weights `P : Ω → ℝ`
(nonnegative; most lemmas need no normalisation). This is the setting of the proofs of
[Li23, Lemma 5.1] and [CL22, Theorem 5], which fix one random variable after another: fixing `Z`
is the decomposition of `P` along the fibres of `Z`, and every statement is "conditioned on `Z`".

* `law P X`: the law of `X`;
* `CloseU P R Z ε`: `(R ≈_ε U) | Z`, i.e. `SD((R, Z), (U, Z)) ≤ ε`;
* `CondMinEnt P X Z k`: average conditional min-entropy `H̃∞(X | Z) ≥ k` [DORS08];
* `CondIndep P A B Z`: `A ↔ Z ↔ B` is a Markov chain.
-/
import Mathlib

open Finset

namespace Prob

section Law

variable {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]

/-- The law of `X` under the weights `P`. -/
def law (P : Ω → ℝ) (X : Ω → α) (a : α) : ℝ := ∑ ω, if X ω = a then P ω else 0

lemma law_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (a : α) : 0 ≤ law P X a :=
  sum_nonneg fun ω _ => by split_ifs <;> simp [hP ω]

lemma sum_law [Fintype α] (P : Ω → ℝ) (X : Ω → α) : ∑ a, law P X a = ∑ ω, P ω := by
  unfold law; rw [sum_comm]; exact sum_congr rfl fun ω _ => by rw [sum_ite_eq]; simp

lemma law_congr (P : Ω → ℝ) {X : Ω → α} {Y : Ω → β} {a : α} {b : β}
    (h : ∀ ω, X ω = a ↔ Y ω = b) : law P X a = law P Y b := by
  unfold law; exact sum_congr rfl fun ω _ => by simp only [h ω]

/-- The law of a function of `X`. -/
lemma law_comp [Fintype α] (P : Ω → ℝ) (X : Ω → α) (f : α → β) (b : β) :
    law P (fun ω => f (X ω)) b = ∑ a, if f a = b then law P X a else 0 := by
  unfold law
  symm
  calc _ = ∑ a, ∑ ω, (if X ω = a then (if f a = b then P ω else 0) else 0) :=
        sum_congr rfl fun a _ => by
          split_ifs with h
          · exact sum_congr rfl fun ω _ => by split_ifs <;> rfl
          · simp
    _ = _ := by
        rw [sum_comm]; exact sum_congr rfl fun ω _ => by rw [sum_ite_eq]; simp

/-- The marginal of a pair. -/
lemma law_fst [Fintype β] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b, law P (fun ω => (X ω, Y ω)) (a, b) = law P X a := by
  unfold law; rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : X ω = a
  · rw [sum_eq_single (Y ω)] <;> simp_all [Prod.ext_iff]
  · exact (sum_eq_zero fun b _ => by simp [Prod.ext_iff, h]).trans (by simp [h])

lemma law_snd [Fintype α] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a, law P (fun ω => (X ω, Y ω)) (a, b) = law P Y b := by
  unfold law; rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : Y ω = b
  · rw [sum_eq_single (X ω)] <;> simp_all [Prod.ext_iff]
  · exact (sum_eq_zero fun a _ => by simp [Prod.ext_iff, h]).trans (by simp [h])

lemma law_pair_le_left [Fintype β] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → α) (Y : Ω → β)
    (a : α) (b : β) : law P (fun ω => (X ω, Y ω)) (a, b) ≤ law P X a := by
  rw [← law_fst P X Y a]
  exact single_le_sum (f := fun b => law P (fun ω => (X ω, Y ω)) (a, b))
    (fun b _ => law_nonneg hP _ _) (mem_univ b)

end Law

section Fibre

variable {Ω α β γ : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- Total mass of the weights. -/
def mass (P : Ω → ℝ) : ℝ := ∑ ω, P ω

/-- The weights restricted to the fibre `W = w`: conditioning on `W = w`, unnormalised. -/
def fib (P : Ω → ℝ) (W : Ω → γ) (w : γ) (ω : Ω) : ℝ := if W ω = w then P ω else 0

lemma fib_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (W : Ω → γ) (w : γ) (ω : Ω) :
    0 ≤ fib P W w ω := by unfold fib; split_ifs <;> simp [hP ω]

lemma mass_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) : 0 ≤ mass P := sum_nonneg fun ω _ => hP ω

lemma sum_fib [Fintype γ] (P : Ω → ℝ) (W : Ω → γ) (ω : Ω) : ∑ w, fib P W w ω = P ω := by
  unfold fib; rw [sum_ite_eq]; simp

lemma mass_fib (P : Ω → ℝ) (W : Ω → γ) (w : γ) : mass (fib P W w) = law P W w := rfl

lemma law_fib (P : Ω → ℝ) (X : Ω → α) (W : Ω → γ) (a : α) (w : γ) :
    law (fib P W w) X a = law P (fun ω => (X ω, W ω)) (a, w) := by
  unfold law fib
  exact sum_congr rfl fun ω _ => by by_cases h1 : X ω = a <;> by_cases h2 : W ω = w <;> simp [h1, h2]

lemma law_sum {ι : Type*} (s : Finset ι) (P : ι → Ω → ℝ) (X : Ω → α) (a : α) :
    law (fun ω => ∑ i ∈ s, P i ω) X a = ∑ i ∈ s, law (P i) X a := by
  unfold law; rw [sum_comm]; exact sum_congr rfl fun ω _ => by split_ifs <;> simp

lemma law_eq_sum_fib [Fintype γ] (P : Ω → ℝ) (X : Ω → α) (W : Ω → γ) (a : α) :
    law P X a = ∑ w, law (fib P W w) X a := by
  rw [← law_sum]; simp only [sum_fib]

/-- A fibre of a fibre. -/
lemma fib_fib (P : Ω → ℝ) (W : Ω → γ) (V : Ω → β) (w : γ) (v : β) :
    fib (fib P W w) V v = fib P (fun ω => (W ω, V ω)) (w, v) := by
  funext ω; unfold fib; by_cases h1 : W ω = w <;> by_cases h2 : V ω = v <;> simp [h1, h2]

/-- Fibres of a function of `W` are sums of fibres of `W`. -/
lemma fib_comp [Fintype γ] (P : Ω → ℝ) (W : Ω → γ) (f : γ → β) (b : β) :
    fib P (fun ω => f (W ω)) b = fun ω => ∑ w ∈ univ.filter (fun w => f w = b), fib P W w ω := by
  funext ω; unfold fib; rw [sum_ite_eq]; simp [eq_comm]

end Fibre

end Prob
