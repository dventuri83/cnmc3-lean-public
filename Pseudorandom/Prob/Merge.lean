/-
# The independence-merging lemma [CL22, Lemma 3.26]

Stated for abstract variables: `A` is everything on the source side (`X` and its tampered copies),
`B` everything on the seed side (`Y` and its tampered copies), `A ↔ Z ↔ B`. The source is
`X = fx(A)`, the seed `Y = fy(B)`, the tampered seeds that `Y` is uniform against are
`Y_S = gS(B)`, the tampered sources that `X` keeps entropy against are `X_T = gT(A)`.
The outputs on the tampered copies are `W_S = hS(A, Y_S)` (with at most `2^ℓ` values) and
`W_T = hT(X_T, B)`. In [CL22], `W_S = (Ext(X_j, Y_j))_{j ∈ S}` and `W_T = (Ext(X_j, Y_j))_{j ∈ T}`;
`W_{S ∪ T}` is a function of `(W_S, W_T)`.

Conclusion: `(Ext(X, Y) ≈_{ε + 2^{-s} + δ} U) | (W_S, W_T, B, Z)`; [CL22] takes `2^{-s} = ε`.
-/
import Pseudorandom.Prob.Fix

open Finset

namespace Prob

variable {Ω α β' ζ β σ ρ η τ κ κ' : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
  [Fintype β'] [DecidableEq β'] [Fintype ζ] [DecidableEq ζ] [Fintype β] [DecidableEq β]
  [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] [Fintype η] [DecidableEq η]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

theorem indep_merge [Nonempty β] [Nonempty σ] [Nonempty ρ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {A : Ω → α} {B : Ω → β'} {Z : Ω → ζ}
    (fx : α → β) (fy : β' → σ) (gS : β' → η) (gT : α → τ) (hS : α → η → κ) (hT : τ → β' → κ')
    {E : β → σ → ρ} {k ℓ s ε δ : ℝ} (hε : 0 ≤ ε) (hE : IsSExt E k ε)
    (hM : Markov P A Z B)
    (hY : dev P (fun ω => fy (B ω)) (fun ω => (Z ω, gS (B ω))) ≤ δ * mass P)
    (hX : CondMinEnt P (fun ω => fx (A ω)) (fun ω => (Z ω, gT (A ω))) (k + ℓ + s))
    (hκ : (Fintype.card κ : ℝ) ≤ 2 ^ ℓ) :
    dev P (fun ω => E (fx (A ω)) (fy (B ω)))
      (fun ω => ((hS (A ω) (gS (B ω)), hT (gT (A ω)) (B ω)), (B ω, Z ω))) ≤
      (ε + 2 ^ (-s) + δ) * mass P := by
  classical
  -- the variables fixed in the proof: `Z`, `Y_S`, `X_T`, `W_S`
  set C1 : Ω → ζ × η := fun ω => (Z ω, gS (B ω)) with hC1
  set D : Ω → τ × κ := fun ω => (gT (A ω), hS (A ω) (gS (B ω))) with hD
  set F : Ω → (ζ × η) × (τ × κ) := fun ω => (C1 ω, D ω) with hF
  set W : Ω → ρ := fun ω => E (fx (A ω)) (fy (B ω)) with hW
  set C : Ω → (κ × κ') × (β' × ζ) :=
    fun ω => ((hS (A ω) (gS (B ω)), hT (gT (A ω)) (B ω)), (B ω, Z ω)) with hC
  -- independence of the two sides on the fibres of `C1`
  have hI1 : ∀ c : ζ × η, Indep (fib P C1 c) A B := by
    rintro ⟨z, y⟩
    rw [hC1, ← fib_fib]
    exact indep_fib_right (fib_nonneg hP Z z) gS y (hM z)
  -- on the fibre `C1 = (z, y)`, `D` is a function of `A`
  have hD1 : ∀ (c : ζ × η) ω, fib P C1 c ω ≠ 0 → D ω = (fun a => (gT a, hS a c.2)) (A ω) := by
    intro c ω hω
    have := (fib_ne_zero hω).1
    simp only [hC1, Prod.ext_iff] at this
    simp [hD, this.2]
  have hIF : ∀ f, Indep (fib P F f) A B := by
    rintro ⟨c, d⟩
    rw [hF, ← fib_fib, fib_congr_ae (hD1 c) d]
    exact indep_fib_left (fib_nonneg hP C1 c) (fun a => (gT a, hS a c.2)) d (hI1 c)
  -- step 1: more conditioning, then split over the fibres of `F`
  have step1 : dev P W C ≤ ∑ f, dev (fib P F f) W C := by
    rw [← dev_pair]; exact dev_le_of_ae Prod.fst fun _ _ => rfl
  -- step 2: each fibre
  have step2 : ∀ f, dev (fib P F f) W C ≤ ε * mass (fib P F f) + sdU (fib P F f) (fun ω => fy (B ω)) +
      (if MinEnt (fib P F f) (fun ω => fx (A ω)) k then 0 else law P F f) := by
    rintro ⟨⟨z, y⟩, ⟨xt, w⟩⟩
    set Q := fib P F ((z, y), (xt, w)) with hQ
    have hQ0 : ∀ ω, 0 ≤ Q ω := fib_nonneg hP F _
    have h2a : dev Q W C ≤ dev Q W (fun ω => (fy (B ω), B ω)) := by
      refine dev_le_of_ae (fun yb : σ × β' => ((w, hT xt yb.2), (yb.2, z))) fun ω hω => ?_
      have := (fib_ne_zero hω).1
      simp only [hF, hC1, hD, Prod.ext_iff] at this
      simp only [hC, Prod.ext_iff]
      exact ⟨⟨this.2.2, by rw [this.2.1]⟩, trivial, this.1.1⟩
    have hIQ : Indep Q (fun ω => fx (A ω)) (fun ω => (fy (B ω), B ω)) :=
      indep_comp fx (fun b => (fy b, b)) (hIF _)
    have hdm := dev_le_mass hQ0 W C
    have hsd := sdU_nonneg Q (fun ω => fy (B ω))
    have hmQ := mass_nonneg hQ0
    split_ifs with hgood
    · have := dev_ext hQ0 hE (S := fun ω => fy (B ω)) (V := B) hIQ hgood
      linarith
    · rw [← mass_fib]
      have : 0 ≤ ε * mass Q := mul_nonneg hε hmQ
      linarith
  -- step 3: the three sums
  have hsum_mass : ∑ f, mass (fib P F f) = mass P := sum_law P F
  have hbad : ∑ f, (if MinEnt (fib P F f) (fun ω => fx (A ω)) k then 0 else law P F f) ≤
      2 ^ (-s) * mass P := by
    have h1 : Markov P (fun ω => fx (A ω)) (fun ω => (Z ω, gT (A ω))) (fun ω => gS (B ω)) :=
      markov_comp fx gS (markov_fix_left hP (fun a _ => gT a) hM)
    have h2 := condMinEnt_markov hP h1 hX
    have h3 := condMinEnt_pair hP (fun ω => hS (A ω) (gS (B ω))) hκ h2
    have h4 : CondMinEnt P (fun ω => fx (A ω)) F (k + ℓ + s - ℓ) :=
      condMinEnt_comp (fun p => ((p.1.1.1, p.1.2), (p.1.1.2, p.2))) h3
    have := mass_bad_le hP s h4
    rwa [show k + ℓ + s - ℓ - s = k by ring] at this
  have hsd : ∑ f, sdU (fib P F f) (fun ω => fy (B ω)) ≤ δ * mass P := by
    rw [Fintype.sum_prod_type]
    calc _ = ∑ c, sdU (fib P C1 c) (fun ω => fy (B ω)) := by
          refine sum_congr rfl fun c _ => ?_
          simp_rw [hF, ← fib_fib]
          refine sum_sdU_fib_indep (fib_nonneg hP C1 c) ?_
          exact indep_congr_ae (fun ω hω => (hD1 c ω hω).symm) (fun _ _ => rfl)
            (indep_comp (fun a => (gT a, hS a c.2)) fy (hI1 c))
      _ = dev P (fun ω => fy (B ω)) C1 := (dev_eq_sum_sdU _ _ _).symm
      _ ≤ δ * mass P := hY
  calc dev P W C ≤ ∑ f, dev (fib P F f) W C := step1
    _ ≤ ∑ f, (ε * mass (fib P F f) + sdU (fib P F f) (fun ω => fy (B ω)) +
        (if MinEnt (fib P F f) (fun ω => fx (A ω)) k then 0 else law P F f)) :=
        sum_le_sum fun f _ => step2 f
    _ = ε * ∑ f, mass (fib P F f) + ∑ f, sdU (fib P F f) (fun ω => fy (B ω)) +
        ∑ f, (if MinEnt (fib P F f) (fun ω => fx (A ω)) k then 0 else law P F f) := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum]
    _ ≤ ε * mass P + δ * mass P + 2 ^ (-s) * mass P := by
        rw [hsum_mass]; linarith
    _ = _ := by ring

end Prob
