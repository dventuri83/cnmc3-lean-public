/-
# One extraction step with a weak seed, conditionally

`ext_step_weak`: with `A ↔ Z ↔ B`, a source `X = fx(A, Z)` with worst-case min-entropy `k` given
`Z`, and a seed `S = fS(B, Z)` with `Pr[S = s | Z = z] ≤ 2^Δ / |σ|`, a strong `(k, ε)`-extractor
gives `dev(Ext(X, S) | (S, B, Z)) ≤ 2^Δ ε · mass`.

In [Li23, proof of Lemma 5.1] this is the step "`W_{i,s} = Raz(Y, S_{i,s})`... is close to uniform
given `S_{i,s}`" with Raz's extractor replaced by the (L2) hash with a seed of rate `0.9`
(`dev_ext_weak`); see `NOTES.md`.
-/
import Pseudorandom.Li51.Wme
import Pseudorandom.LinExt.WeakSeed

open Finset

namespace Prob

variable {Ω α β ζ ν σ ρ : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype ζ] [DecidableEq ζ] [Fintype ν] [DecidableEq ν] [Fintype σ]
  [DecidableEq σ] [Fintype ρ] [DecidableEq ρ]

theorem ext_step_weak [Nonempty ν] [Nonempty σ] [Nonempty ρ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {A : Ω → α} {B : Ω → β} {Z : Ω → ζ} (hM : Markov P A Z B)
    (fx : α → ζ → ν) (fS : β → ζ → σ) {E : ν → σ → ρ} {k ε Δ : ℝ}
    (hE : IsSExt E k ε)
    (hX : WME P (fun ω => fx (A ω) (Z ω)) Z k)
    (hS : ∀ s z, law P (fun ω => (fS (B ω) (Z ω), Z ω)) (s, z) ≤
      (2 : ℝ) ^ Δ * law P Z z / Fintype.card σ) :
    dev P (fun ω => E (fx (A ω) (Z ω)) (fS (B ω) (Z ω)))
      (fun ω => ((fS (B ω) (Z ω), B ω), Z ω)) ≤ (2 : ℝ) ^ Δ * ε * mass P := by
  rw [dev_pair]
  have hfib : ∀ z, dev (fib P Z z) (fun ω => E (fx (A ω) (Z ω)) (fS (B ω) (Z ω)))
      (fun ω => (fS (B ω) (Z ω), B ω)) ≤ (2 : ℝ) ^ Δ * ε * law P Z z := by
    intro z
    have hQ0 : ∀ ω, 0 ≤ fib P Z z ω := fib_nonneg hP Z z
    -- on the fibre `Z = z`, replace `Z ω` by `z` everywhere
    have hae : ∀ ω, fib P Z z ω ≠ 0 → Z ω = z := fun ω hω => (fib_ne_zero hω).1
    have e1 : dev (fib P Z z) (fun ω => E (fx (A ω) (Z ω)) (fS (B ω) (Z ω)))
        (fun ω => (fS (B ω) (Z ω), B ω)) =
        dev (fib P Z z) (fun ω => E (fx (A ω) z) (fS (B ω) z)) (fun ω => (fS (B ω) z, B ω)) := by
      have hf : fib P Z z = fun ω => fib P Z z ω := rfl
      unfold dev law
      congr 1; refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => ?_
      congr 1; congr 1
      · refine sum_congr rfl fun ω _ => ?_
        by_cases h0 : fib P Z z ω = 0
        · simp [h0]
        · simp only [hae ω h0]
      · congr 1; refine sum_congr rfl fun ω _ => ?_
        by_cases h0 : fib P Z z ω = 0
        · simp [h0]
        · simp only [hae ω h0]
    rw [e1]
    have hI : Indep (fib P Z z) (fun ω => fx (A ω) z) (fun ω => (fS (B ω) z, B ω)) :=
      indep_comp (fun a => fx a z) (fun b => (fS b z, b)) (hM z)
    have hXm : MinEnt (fib P Z z) (fun ω => fx (A ω) z) k := by
      intro x
      rw [mass_fib, law_fib]
      have := hX x z
      refine le_trans (le_of_eq ?_) this
      unfold law; refine sum_congr rfl fun ω _ => ?_
      by_cases h : Z ω = z
      · simp [h]
      · simp [h]
    have hSm : ∀ s, law (fib P Z z) (fun ω => fS (B ω) z) s ≤
        (2 : ℝ) ^ Δ * mass (fib P Z z) / Fintype.card σ := by
      intro s
      rw [mass_fib, law_fib]
      refine le_trans (le_of_eq ?_) (hS s z)
      unfold law; refine sum_congr rfl fun ω _ => ?_
      by_cases h : Z ω = z
      · simp [h]
      · simp [h]
    have := dev_ext_weak hQ0 hE hI hXm hSm
    rwa [mass_fib] at this
  calc ∑ z, dev (fib P Z z) _ _ ≤ ∑ z, (2 : ℝ) ^ Δ * ε * law P Z z := sum_le_sum fun z _ => hfib z
    _ = _ := by rw [← mul_sum, sum_law]; rfl

end Prob
