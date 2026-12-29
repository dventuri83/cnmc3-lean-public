/-
# One step of alternating extraction

`ext_step`: with `A ↔ Z ↔ B`, a seed `S = fS(B, Z)` that is `δ`-close to uniform given `Z`, and a
source `X = fx(A, Z)` with `H̃∞(X | Z) ≥ k + s`, a strong `(k, ε)`-extractor gives
`dev(Ext(X, S) | (Z, B)) ≤ (ε + 2^{-s})·mass + δ` (`δ` absolute).

This is the step used in every round of the proofs of [Chattopadhyay16, Lemmas 3.1.1, 3.2.1,
3.3.1] ("since `S_{i+1}` is close to uniform and independent of `X`, `R_{i+1} = Ext_w(X, S_{i+1})`
is close to uniform even after fixing `S_{i+1}` and the variables of the other side"). The two
players' steps are the same lemma with the sides exchanged (`markov_symm`).
-/
import Pseudorandom.Prob.Merge

open Finset

namespace Prob

variable {Ω α β ζ ν σ ρ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype ζ] [DecidableEq ζ] [Fintype ν] [DecidableEq ν] [Fintype σ]
  [DecidableEq σ] [Fintype ρ] [DecidableEq ρ]

theorem ext_step [Nonempty ν] [Nonempty σ] [Nonempty ρ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {A : Ω → α} {B : Ω → β} {Z : Ω → ζ} (hM : Markov P A Z B)
    (fx : α → ζ → ν) (fS : β → ζ → σ) {E : ν → σ → ρ} {k s ε δ : ℝ} (hε : 0 ≤ ε)
    (hE : IsSExt E k ε)
    (hS : dev P (fun ω => fS (B ω) (Z ω)) Z ≤ δ)
    (hX : CondMinEnt P (fun ω => fx (A ω) (Z ω)) Z (k + s)) :
    dev P (fun ω => E (fx (A ω) (Z ω)) (fS (B ω) (Z ω))) (fun ω => (Z ω, B ω)) ≤
      (ε + 2 ^ (-s)) * mass P + δ := by
  classical
  set X : Ω → ν := fun ω => fx (A ω) (Z ω) with hXdef
  set S : Ω → σ := fun ω => fS (B ω) (Z ω) with hSdef
  -- split over the fibres of `Z`
  rw [dev_congr_cond (Z := fun ω => (B ω, Z ω)) (Z' := fun ω => (Z ω, B ω)) P _ (fun p : β × ζ => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ => rfl)
    (fun _ => rfl), dev_pair]
  have hfib : ∀ z, dev (fib P Z z) (fun ω => E (X ω) (S ω)) B ≤
      ε * law P Z z + sdU (fib P Z z) S +
        (if MinEnt (fib P Z z) X k then 0 else law P Z z) := by
    intro z
    have hQ0 : ∀ ω, 0 ≤ fib P Z z ω := fib_nonneg hP Z z
    have hm : mass (fib P Z z) = law P Z z := mass_fib P Z z
    -- on the fibre, `X` is a function of `A` and `(S, B)` a function of `B`
    have hI : Indep (fib P Z z) X (fun ω => (S ω, B ω)) := by
      refine indep_congr_ae (X := fun ω => (fun a => fx a z) (A ω))
        (Y := fun ω => (fun b => (fS b z, b)) (B ω)) (fun ω hω => ?_) (fun ω hω => ?_)
        (indep_comp (fun a => fx a z) (fun b => (fS b z, b)) (hM z))
      · simp [hXdef, (fib_ne_zero hω).1]
      · simp [hSdef, (fib_ne_zero hω).1]
    have hdm := dev_le_mass hQ0 (fun ω => E (X ω) (S ω)) B
    have hsd := sdU_nonneg (fib P Z z) S
    have hl := law_nonneg hP Z z
    split_ifs with hgood
    · have h1 := dev_ext hQ0 hE (V := B) hI hgood
      have h2 : dev (fib P Z z) (fun ω => E (X ω) (S ω)) B ≤
          dev (fib P Z z) (fun ω => E (X ω) (S ω)) (fun ω => (S ω, B ω)) :=
        dev_le_of_ae (fun p : σ × β => p.2) fun _ _ => rfl
      rw [hm] at h1; linarith
    · rw [hm] at hdm
      have : 0 ≤ ε * law P Z z := mul_nonneg hε hl
      linarith
  have hbad := mass_bad_le hP s hX
  rw [show k + s - s = k by ring] at hbad
  have hsdS : ∑ z, sdU (fib P Z z) S ≤ δ := by
    rw [← dev_eq_sum_sdU]; exact hS
  calc ∑ z, dev (fib P Z z) (fun ω => E (X ω) (S ω)) B
      ≤ ∑ z, (ε * law P Z z + sdU (fib P Z z) S +
          (if MinEnt (fib P Z z) X k then 0 else law P Z z)) := sum_le_sum fun z _ => hfib z
    _ = ε * mass P + ∑ z, sdU (fib P Z z) S +
          ∑ z, (if MinEnt (fib P Z z) X k then 0 else law P Z z) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_law]; rfl
    _ ≤ ε * mass P + δ + 2 ^ (-s) * mass P := by linarith
    _ = _ := by ring

end Prob
