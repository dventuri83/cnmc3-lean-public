/-
# Tools for the Li17 correlation breaker

* `cround`: a `round` whose source is only known to be close to uniform at the round's
  conditioning. "We proceed as if the source were uniform" ([Li17, proof of Lemma 5.3]): the
  weights are capped (`exists_cap`), the round is run, and the weights are restored; the price is
  twice the distance of the source.
* `markov_addA`, `markov_addB`: fixing a variable of one side keeps the Markov chain.
* `condMinEnt_of_fn`: coarser conditioning keeps the conditional min-entropy.
-/
import Pseudorandom.CB.Round
import Pseudorandom.Li17.Block

open Finset

namespace Prob

variable {Ω α β ζ ζ' φ γ ν σ ρ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype ζ] [DecidableEq ζ] [Fintype ζ'] [DecidableEq ζ'] [Fintype φ]
  [DecidableEq φ] [Fintype γ] [DecidableEq γ] [Fintype ν] [DecidableEq ν] [Fintype σ]
  [DecidableEq σ] [Fintype ρ] [DecidableEq ρ]

lemma markov_addA {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {C : Ω → ζ} {B : Ω → β}
    (hM : Markov P A C B) {F : Ω → φ} (hF : Side A C F) :
    Markov P A (fun ω => (C ω, F ω)) B := by
  obtain ⟨f, hf⟩ := hF
  have h1 := markov_fix_left hP f hM
  have e1 : (fun ω => (C ω, f (A ω) (C ω))) = fun ω => (C ω, F ω) := funext fun ω => by rw [hf]
  rwa [e1] at h1

lemma markov_addB {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {C : Ω → ζ} {B : Ω → β}
    (hM : Markov P A C B) {G : Ω → φ} (hG : Side B C G) :
    Markov P A (fun ω => (C ω, G ω)) B :=
  markov_symm (markov_addA hP (markov_symm hM) hG)

lemma condMinEnt_of_fn {P : Ω → ℝ} {X : Ω → ν} {Z : Ω → ζ} {Z' : Ω → ζ'} {k : ℝ}
    (f : ζ → ζ') (hf : ∀ ω, Z' ω = f (Z ω)) (h : CondMinEnt P X Z k) : CondMinEnt P X Z' k := by
  have e : Z' = fun ω => f (Z ω) := funext hf
  rw [e]; exact condMinEnt_comp f h

lemma markov_congr {P : Ω → ℝ} {A : Ω → α} {C : Ω → ζ} {C' : Ω → ζ'} {B : Ω → β}
    (f : ζ → ζ') (g : ζ' → ζ) (hf : ∀ ω, C' ω = f (C ω)) (hg : ∀ ω, C ω = g (C' ω))
    (hM : Markov P A C B) : Markov P A C' B := by
  intro c'
  by_cases hc : ∃ ω, C' ω = c'
  · obtain ⟨ω0, hω0⟩ := hc
    have e : fib P C' c' = fib P C (g c') := by
      funext ω; unfold fib
      by_cases h1 : C' ω = c'
      · rw [if_pos h1, if_pos (by rw [hg, h1])]
      · rw [if_neg h1, if_neg]
        intro h2; apply h1; rw [hf, h2, ← hω0, ← hg, ← hf]
    rw [e]; exact hM (g c')
  · push_neg at hc
    have e : fib P C' c' = fun _ => 0 := by funext ω; unfold fib; rw [if_neg (hc ω)]
    rw [e]; intro x y; simp [law, mass]

/-- **Capped round**: as `round`, but the source `X` is only known to be `DX`-close to uniform
given the round's conditioning `C`; it costs `2 DX`. -/
theorem cround [Nonempty ν] [Nonempty σ] [Nonempty ρ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {A : Ω → α} {C : Ω → ζ} {B : Ω → β} (hM : Markov P A C B) {X : Ω → ν} (hX : Side A C X)
    {S : Ω → σ} (hS : Side B C S) {F : Ω → φ} (hF : Side A C F) {G : Ω → γ} (hG : Side B C G)
    {E : ν → σ → ρ} {k s ε D DX nX LF : ℝ} (hε : 0 ≤ ε) (hE : IsSExt E k ε)
    (hD : dev P S C ≤ D) (hXd : dev P X C ≤ DX) (hcard : (Fintype.card ν : ℝ) = 2 ^ nX)
    (hFc : (Fintype.card φ : ℝ) ≤ 2 ^ LF) (hk : k + s ≤ nX - 2 - LF) (h2 : 2 * DX ≤ mass P) :
    dev P (fun ω => E (X ω) (S ω)) (fun ω => ((C ω, F ω), G ω)) ≤
      (ε + 2 ^ (-s)) * mass P + D + 2 * DX := by
  obtain ⟨gX, hgX⟩ := hX
  obtain ⟨w, hw, hloss, hMw, hent⟩ := exists_cap hP (markov_symm hM) gX hgX hXd h2
  set P' : Ω → ℝ := fun ω => P ω * w (A ω) (C ω) with hP'
  have h0' : ∀ ω, 0 ≤ P' ω := fun ω => mul_nonneg (hP ω) (hw _ _).1
  have h1' : ∀ ω, P' ω ≤ P ω := fun ω => mul_le_of_le_one_right (hP ω) (hw _ _).2
  have hmass' : mass P' ≤ mass P := sum_le_sum fun ω _ => h1' ω
  have hM' : Markov P' A C B := markov_symm hMw
  have hlog : Real.logb 2 (Fintype.card ν) = nX := by
    rw [hcard, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog] at hent
  have hH : CondMinEnt P' X (fun ω => (C ω, F ω)) (k + s) :=
    condMinEnt_mono (by linarith) h0' (condMinEnt_pair h0' F hFc hent)
  have hD' : dev P' S C ≤ D + DX := by
    have := dev_le_weights h1' S C; linarith
  have key := round h0' hM' ⟨gX, hgX⟩ hS hF hG hε hE hD' hH
  have back := dev_le_weights' h1' (fun ω => E (X ω) (S ω)) (fun ω => ((C ω, F ω), G ω))
  have hε2 : 0 ≤ ε + 2 ^ (-s) := by positivity
  have : (ε + 2 ^ (-s)) * mass P' ≤ (ε + 2 ^ (-s)) * mass P :=
    mul_le_mul_of_nonneg_left hmass' hε2
  linarith

end Prob
