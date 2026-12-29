/-
# Small tools for the assembly of [Li23, Lemma 5.1]

* `law_mul_cond`, `wme_mul_cond`, `dev_mul_cond`: reweighting by a function of the conditioning;
* `wme_of_indep`: an independent conditioning keeps min-entropy, in worst-case form;
* `drop_light`: from a bound `Pr[Y = y, Z = z] ≤ c·w(z)` by a reference `w ≥ Pr[Z = ·]` to
  worst-case min-entropy, after removing the fibres of `Z` with `Pr[Z = z] < 2^{-e} w(z)`;
* `cme_of_mass`: average conditional min-entropy on smaller weights, losing the log of the mass
  ratio;
* `dev_indep_extra`: conditioning a function of independent `X` and `Y` on extra information
  about the side of `Y` does not change its distance from uniform.
-/
import Pseudorandom.Li51.Wme

open Finset

namespace Prob

variable {Ω α β ζ γ ρ ν : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype ζ] [DecidableEq ζ] [Fintype γ] [DecidableEq γ] [Fintype ρ]
  [DecidableEq ρ] [Fintype ν] [DecidableEq ν]

lemma law_mul_cond (P : Ω → ℝ) (Y : Ω → γ) (Z : Ω → ζ) (g : ζ → ℝ) (y : γ) (z : ζ) :
    law (fun ω => P ω * g (Z ω)) (fun ω => (Y ω, Z ω)) (y, z) =
      g z * law P (fun ω => (Y ω, Z ω)) (y, z) := by
  unfold law; rw [mul_sum]; refine sum_congr rfl fun ω _ => ?_
  by_cases h : (Y ω, Z ω) = (y, z)
  · rw [if_pos h, if_pos h]; show P ω * g (Z ω) = g z * P ω
    have hz : Z ω = z := (Prod.ext_iff.1 h).2
    rw [hz]; ring
  · simp [h]

lemma law_mul_cond' (P : Ω → ℝ) (Z : Ω → ζ) (g : ζ → ℝ) (z : ζ) :
    law (fun ω => P ω * g (Z ω)) Z z = g z * law P Z z := by
  unfold law; rw [mul_sum]; refine sum_congr rfl fun ω _ => ?_
  by_cases h : Z ω = z
  · rw [if_pos h, if_pos h]; show P ω * g (Z ω) = g z * P ω
    rw [h]; ring
  · simp [h]

lemma wme_mul_cond {P : Ω → ℝ} {Y : Ω → γ} {Z : Ω → ζ} {k : ℝ} (g : ζ → ℝ)
    (hg : ∀ z, 0 ≤ g z) (h : WME P Y Z k) : WME (fun ω => P ω * g (Z ω)) Y Z k := by
  intro y z
  rw [law_mul_cond, law_mul_cond']
  calc g z * law P (fun ω => (Y ω, Z ω)) (y, z) ≤ g z * ((2 : ℝ) ^ (-k) * law P Z z) :=
        mul_le_mul_of_nonneg_left (h y z) (hg z)
    _ = _ := by ring

lemma dev_mul_cond [Nonempty ρ] (P : Ω → ℝ) (R : Ω → ρ) (Z : Ω → ζ) (g : ζ → ℝ)
    (hg : ∀ z, 0 ≤ g z ∧ g z ≤ 1) : dev (fun ω => P ω * g (Z ω)) R Z ≤ dev P R Z := by
  unfold dev
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => sum_le_sum fun z _ => ?_) (by norm_num)
  rw [law_mul_cond, law_mul_cond', mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (hg z).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hg z).2

/-- An independent conditioning keeps min-entropy, in worst-case form. -/
lemma wme_of_indep {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → γ} {Z : Ω → ζ} {k : ℝ}
    (hI : Indep P X Z) (hX : MinEnt P X k) : WME P X Z k := by
  intro x z
  rcases (mass_nonneg hP).lt_or_eq with hm | hm
  · have e := hI x z
    have : law P (fun ω => (X ω, Z ω)) (x, z) = law P X x * law P Z z / mass P := by
      rw [eq_div_iff hm.ne']; exact e
    rw [this, div_le_iff₀ hm]
    calc law P X x * law P Z z ≤ (2 : ℝ) ^ (-k) * mass P * law P Z z :=
          mul_le_mul_of_nonneg_right (hX x) (law_nonneg hP Z z)
      _ = _ := by ring
  · rw [law_eq_zero_of_mass_zero hP hm.symm, law_eq_zero_of_mass_zero hP hm.symm]; simp

/-- **Removing light fibres.** If `Pr[Z = z] ≤ w(z)` and `Pr[Y = y, Z = z] ≤ c·w(z)`, then after
removing the fibres with `Pr[Z = z] < 2^{-e} w(z)` (mass at most `2^{-e} Σ w`), `Y` has worst-case
min-entropy `-log₂ c - e` given `Z`. The removal multiplies the weights by an indicator of `Z`. -/
lemma drop_light {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {Z : Ω → ζ} (w : ζ → ℝ) (hw : ∀ z, 0 ≤ w z)
    (e : ℝ) :
    ∃ G : ζ → ℝ, (∀ z, 0 ≤ G z ∧ G z ≤ 1) ∧
      mass P - mass (fun ω => P ω * G (Z ω)) ≤ (2 : ℝ) ^ (-e) * ∑ z, w z ∧
      ∀ (Y : Ω → γ) (k : ℝ), (∀ y z, law P (fun ω => (Y ω, Z ω)) (y, z) ≤ (2 : ℝ) ^ (-k) * w z) →
        WME (fun ω => P ω * G (Z ω)) Y Z (k - e) := by
  classical
  set G : ζ → ℝ := fun z => if (2 : ℝ) ^ (-e) * w z ≤ law P Z z then 1 else 0 with hG
  refine ⟨G, fun z => by simp only [hG]; split_ifs <;> norm_num, ?_, ?_⟩
  · have e1 : mass (fun ω => P ω * G (Z ω)) = ∑ z, G z * law P Z z := by
      rw [sum_law_mul P Z G]; unfold mass; exact sum_congr rfl fun ω _ => by ring
    rw [e1, show mass P = ∑ z, law P Z z from (sum_law P Z).symm, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun z _ => ?_
    simp only [hG]; split_ifs with h
    · simp only [one_mul, sub_self]
      exact mul_nonneg (by positivity) (hw z)
    · push_neg at h; simp only [zero_mul, sub_zero]; exact h.le
  · intro Y k hY y z
    rw [law_mul_cond, law_mul_cond']
    simp only [hG]; split_ifs with h
    · rw [one_mul, one_mul]
      calc law P (fun ω => (Y ω, Z ω)) (y, z) ≤ (2 : ℝ) ^ (-k) * w z := hY y z
        _ = (2 : ℝ) ^ (-(k - e)) * ((2 : ℝ) ^ (-e) * w z) := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    · simp

/-- Average conditional min-entropy on smaller weights with at least a `2^{-e}` fraction of the
mass. -/
lemma cme_of_mass {P P' : Ω → ℝ} {X : Ω → ν} {Z : Ω → ζ} {k e : ℝ}
    (h1 : ∀ ω, P' ω ≤ P ω) (hm : mass P ≤ (2 : ℝ) ^ e * mass P')
    (h : CondMinEnt P X Z k) : CondMinEnt P' X Z (k - e) := by
  obtain ⟨b, hb, hs⟩ := h
  refine ⟨b, fun x z => le_trans ?_ (hb x z), ?_⟩
  · unfold law; exact sum_le_sum fun ω _ => by split_ifs <;> simp [h1 ω]
  · calc ∑ z, b z ≤ (2 : ℝ) ^ (-k) * mass P := hs
      _ ≤ (2 : ℝ) ^ (-k) * ((2 : ℝ) ^ e * mass P') := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf

/-- If `X` is independent of `(Y, Y')`, a function `f(X, Y)` has the same distance from uniform
given `(Y, Y')` as given `Y`. -/
lemma dev_indep_extra [Nonempty ρ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → α} {Y : Ω → β}
    {Y' : Ω → γ} (hI : Indep P X (fun ω => (Y ω, Y' ω))) (f : α → β → ρ) :
    dev P (fun ω => f (X ω) (Y ω)) (fun ω => (Y ω, Y' ω)) =
      dev P (fun ω => f (X ω) (Y ω)) Y := by
  rcases (mass_nonneg hP).lt_or_eq with hm | hm
  swap
  · unfold dev; simp [law_eq_zero_of_mass_zero hP hm.symm]
  -- the joint law factorises
  set q : β → ρ → ℝ := fun y r => (∑ x, if f x y = r then law P X x else 0) / mass P with hq
  have hj : ∀ r y y', law P (fun ω => (f (X ω) (Y ω), (Y ω, Y' ω))) (r, (y, y')) =
      q y r * law P (fun ω => (Y ω, Y' ω)) (y, y') := by
    intro r y y'
    have e1 : law P (fun ω => (f (X ω) (Y ω), (Y ω, Y' ω))) (r, (y, y')) =
        ∑ x, if f x y = r then law P (fun ω => (X ω, (Y ω, Y' ω))) (x, (y, y')) else 0 := by
      unfold law
      have e : ∀ x, (if f x y = r then ∑ ω, (if (X ω, (Y ω, Y' ω)) = (x, (y, y')) then P ω else 0)
          else 0) = ∑ ω, (if f x y = r then
            (if (X ω, (Y ω, Y' ω)) = (x, (y, y')) then P ω else 0) else 0) :=
        fun x => by split_ifs <;> simp
      simp only [e]; rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      rw [sum_eq_single (X ω)]
      · by_cases h1 : Y ω = y <;> by_cases h2 : Y' ω = y' <;> simp_all
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    rw [e1, hq, div_mul_eq_mul_div, sum_mul, eq_div_iff hm.ne', sum_mul]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · exact hI x (y, y')
    · simp
  have hj2 : ∀ r y, law P (fun ω => (f (X ω) (Y ω), Y ω)) (r, y) = q y r * law P Y y := by
    intro r y
    have : law P (fun ω => (f (X ω) (Y ω), Y ω)) (r, y) =
        ∑ y', law P (fun ω => (f (X ω) (Y ω), (Y ω, Y' ω))) (r, (y, y')) := by
      unfold law; rw [sum_comm]; refine sum_congr rfl fun ω _ => ?_
      rw [sum_eq_single (Y' ω)]
      · by_cases h1 : f (X ω) (Y ω) = r <;> by_cases h2 : Y ω = y <;> simp [h1, h2]
      · intro y' _ hy'; simp [Ne.symm hy']
      · simp
    rw [this]; simp only [hj]; rw [← mul_sum]
    congr 1
    unfold law; rw [sum_comm]; refine sum_congr rfl fun ω _ => ?_
    rw [sum_eq_single (Y' ω)]
    · by_cases h2 : Y ω = y <;> simp [h2]
    · intro y' _ hy'; simp [Ne.symm hy']
    · simp
  have hY2 : ∀ y, ∑ y', law P (fun ω => (Y ω, Y' ω)) (y, y') = law P Y y := by
    intro y; unfold law; rw [sum_comm]; refine sum_congr rfl fun ω _ => ?_
    rw [sum_eq_single (Y' ω)]
    · by_cases h2 : Y ω = y <;> simp [h2]
    · intro y' _ hy'; simp [Ne.symm hy']
    · simp
  unfold dev; congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  have hlY : ∀ y', law P (fun ω => (Y ω, Y' ω)) (y, y') ≥ 0 := fun _ => law_nonneg hP _ _
  calc ∑ y', |law P (fun ω => (f (X ω) (Y ω), (Y ω, Y' ω))) (r, (y, y')) -
        law P (fun ω => (Y ω, Y' ω)) (y, y') / Fintype.card ρ|
      = ∑ y', |q y r - 1 / Fintype.card ρ| * law P (fun ω => (Y ω, Y' ω)) (y, y') := by
        refine sum_congr rfl fun y' _ => ?_
        rw [hj, ← abs_of_nonneg (hlY y'), ← abs_mul, abs_of_nonneg (hlY y')]; congr 1; ring
    _ = |q y r - 1 / Fintype.card ρ| * law P Y y := by rw [← mul_sum, hY2]
    _ = _ := by
        rw [hj2, ← abs_of_nonneg (law_nonneg hP Y y), ← abs_mul,
          abs_of_nonneg (law_nonneg hP Y y)]; congr 1; ring

end Prob
