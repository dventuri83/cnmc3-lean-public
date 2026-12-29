/-
# Min-entropy and average conditional min-entropy

* `MinEnt P X k`: `H∞(X) ≥ k`, i.e. `Pr[X = x] ≤ 2^{-k}` (unnormalised: `≤ 2^{-k}·mass P`);
* `CondMinEnt P X Z k`: `H̃∞(X | Z) ≥ k` [Li23, Def. 2.9], i.e. `Σ_z max_x Pr[X = x, Z = z] ≤ 2^{-k}`,
  written with a bound `b z` on each column so that no maximum is needed;
* `condMinEnt_pair` = [Li23, Lemma 2.11], `condMinEnt_comp` (less conditioning, more entropy),
  `mass_bad_le` = [Li23, Lemma 2.10], `mass_bad_fix` = [Li23, Lemma 2.24].
-/
import Pseudorandom.Prob.Dev

open Finset

namespace Prob

variable {Ω α ζ ζ' γ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype ζ] [DecidableEq ζ]
  [Fintype ζ'] [DecidableEq ζ'] [Fintype γ] [DecidableEq γ]

/-- `H∞(X) ≥ k`, unnormalised. -/
def MinEnt (P : Ω → ℝ) (X : Ω → α) (k : ℝ) : Prop := ∀ x, law P X x ≤ (2 : ℝ) ^ (-k) * mass P

/-- `H̃∞(X | Z) ≥ k`, unnormalised. -/
def CondMinEnt (P : Ω → ℝ) (X : Ω → α) (Z : Ω → ζ) (k : ℝ) : Prop :=
  ∃ b : ζ → ℝ, (∀ x z, law P (fun ω => (X ω, Z ω)) (x, z) ≤ b z) ∧
    ∑ z, b z ≤ (2 : ℝ) ^ (-k) * mass P

lemma condMinEnt_unit {P : Ω → ℝ} {X : Ω → α} {k : ℝ} (h : MinEnt P X k) :
    CondMinEnt P X (fun _ => ()) k :=
  ⟨fun _ => (2 : ℝ) ^ (-k) * mass P, fun x _ => by
    rw [law_congr P (Y := X) (b := x) fun ω => by simp]; exact h x, by simp⟩

lemma minEnt_of_unit {P : Ω → ℝ} {X : Ω → α} {k : ℝ} (h : CondMinEnt P X (fun _ => ()) k) :
    MinEnt P X k := by
  obtain ⟨b, hb, hs⟩ := h
  intro x
  rw [law_congr P (Y := fun ω => (X ω, ())) (b := (x, ())) fun ω => by simp]
  exact (hb x ()).trans (by simpa using hs)

lemma condMinEnt_mono {P : Ω → ℝ} {X : Ω → α} {Z : Ω → ζ} {k k' : ℝ} (hk : k' ≤ k)
    (hP : ∀ ω, 0 ≤ P ω) (h : CondMinEnt P X Z k) : CondMinEnt P X Z k' := by
  obtain ⟨b, hb, hs⟩ := h
  exact ⟨b, hb, hs.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (mass_nonneg hP))⟩

/-- Less conditioning, more entropy: `H̃∞(X | f(Z)) ≥ H̃∞(X | Z)`. -/
lemma condMinEnt_comp {P : Ω → ℝ} {X : Ω → α} {Z : Ω → ζ} {k : ℝ} (f : ζ → ζ')
    (h : CondMinEnt P X Z k) : CondMinEnt P X (fun ω => f (Z ω)) k := by
  obtain ⟨b, hb, hs⟩ := h
  refine ⟨fun z' => ∑ z, if f z = z' then b z else 0, fun x z' => ?_, ?_⟩
  · rw [law_pair_comp]
    exact sum_le_sum fun z _ => by split_ifs <;> simp [hb x z]
  · rwa [sum_sum_ite_eq]

/-- [Li23, Lemma 2.11]: conditioning on a further variable with at most `2^ℓ` values costs at most
`ℓ` bits. -/
lemma condMinEnt_pair [Nonempty α] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → α} {Z : Ω → ζ}
    {k ℓ : ℝ} (W : Ω → γ) (hW : (Fintype.card γ : ℝ) ≤ (2 : ℝ) ^ ℓ) (h : CondMinEnt P X Z k) :
    CondMinEnt P X (fun ω => (Z ω, W ω)) (k - ℓ) := by
  obtain ⟨b, hb, hs⟩ := h
  have hb0 : ∀ z, 0 ≤ b z := fun z =>
    (law_nonneg hP _ _).trans (hb (Classical.arbitrary α) z)
  refine ⟨fun zw => b zw.1, fun x zw => ?_, ?_⟩
  · refine le_trans ?_ (hb x zw.1)
    rw [law_congr P (Y := fun ω => ((X ω, Z ω), W ω)) (b := ((x, zw.1), zw.2))
      fun ω => by simp [Prod.ext_iff, and_assoc]]
    exact law_pair_le_left hP _ _ _ _
  · rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    calc (Fintype.card γ : ℝ) * ∑ z, b z ≤ 2 ^ ℓ * (2 ^ (-k) * mass P) :=
          mul_le_mul hW hs (sum_nonneg fun z _ => hb0 z) (by positivity)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf

/-- [Li23, Lemma 2.10], unnormalised: the fibres `Z = z` on which `X` has less than `k - s` bits of
min-entropy have total mass at most `2^{-s}·mass P`. -/
lemma mass_bad_le [Nonempty α] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → α} {Z : Ω → ζ} {k : ℝ}
    (s : ℝ) (h : CondMinEnt P X Z k) :
    ∑ z, (open Classical in if MinEnt (fib P Z z) X (k - s) then 0 else law P Z z) ≤
      (2 : ℝ) ^ (-s) * mass P := by
  classical
  obtain ⟨b, hb, hs⟩ := h
  have hb0 : ∀ z, 0 ≤ b z := fun z =>
    (law_nonneg hP _ _).trans (hb (Classical.arbitrary α) z)
  have key : ∀ z, (if MinEnt (fib P Z z) X (k - s) then 0 else law P Z z) ≤
      (2 : ℝ) ^ (k - s) * b z := by
    intro z
    split_ifs with hz
    · exact mul_nonneg (by positivity) (hb0 z)
    · simp only [MinEnt, not_forall, not_le, law_fib, mass_fib] at hz
      obtain ⟨x, hx⟩ := hz
      have h1 := hb x z
      have h2 : (2 : ℝ) ^ (k - s) * (2 : ℝ) ^ (-(k - s)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; simp
      have h3 : (0 : ℝ) < 2 ^ (k - s) := by positivity
      calc law P Z z = 2 ^ (k - s) * (2 ^ (-(k - s)) * law P Z z) := by
            rw [← mul_assoc, h2, one_mul]
        _ ≤ 2 ^ (k - s) * b z := mul_le_mul_of_nonneg_left (hx.le.trans h1) h3.le
  calc _ ≤ ∑ z, (2 : ℝ) ^ (k - s) * b z := sum_le_sum fun z _ => key z
    _ ≤ (2 : ℝ) ^ (k - s) * ((2 : ℝ) ^ (-k) * mass P) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; ring_nf

/-- [Li23, Lemma 2.24], unnormalised: fixing a variable `W` with at most `2^ℓ` values, the fibres
on which `X` has less than `k - ℓ - s` bits of min-entropy have mass at most `2^{-s}·mass P`. -/
lemma mass_bad_fix [Nonempty α] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → α} {k ℓ : ℝ} (s : ℝ)
    (W : Ω → γ) (hW : (Fintype.card γ : ℝ) ≤ (2 : ℝ) ^ ℓ) (h : MinEnt P X k) :
    ∑ w, (open Classical in if MinEnt (fib P W w) X (k - ℓ - s) then 0 else law P W w) ≤
      (2 : ℝ) ^ (-s) * mass P := by
  classical
  have h1 := condMinEnt_comp (fun p : Unit × γ => p.2)
    (condMinEnt_pair hP W hW (condMinEnt_unit h))
  exact mass_bad_le hP s h1

end Prob
