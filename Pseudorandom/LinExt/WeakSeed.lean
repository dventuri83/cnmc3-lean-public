/-
# A strong seeded extractor with a weak seed

If the seed `S` has probability at most `2^Δ / |σ|` at every value (min-entropy `log|σ| - Δ`),
the error of a strong seeded `(k, ε)`-extractor is at most `2^Δ ε` (the extractor property is an
average over uniform seeds, and each seed now has weight at most `2^Δ` times the uniform one).
This replaces Raz's extractor [Li23, Thm. 2.21] (a strong two-source extractor whose second
source has rate `> 1/2`) by the (L2) hash with a seed of rate `0.9`: see `Prob/NOTES.md`.
-/
import Pseudorandom.Prob.Ext
import Pseudorandom.Prob.Dev

open Finset

namespace Prob

variable {Ω β σ ρ γ : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
  [Fintype ρ] [DecidableEq ρ] [Fintype γ] [DecidableEq γ]

/-- **Weak seed.** `(Ext(X, S) ≈_{2^Δ ε} U) | (S, V)` if `X` is independent of `(S, V)`,
`H∞(X) ≥ k`, and `Pr[S = s] ≤ 2^Δ / |σ|`. -/
theorem dev_ext_weak [Nonempty ρ] [Nonempty σ] [Nonempty β] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {E : β → σ → ρ} {k ε : ℝ} (hE : IsSExt E k ε) {X : Ω → β} {S : Ω → σ} {V : Ω → γ}
    (hI : Indep P X (fun ω => (S ω, V ω))) (hX : MinEnt P X k) {Δ : ℝ}
    (hS : ∀ s, law P S s ≤ (2 : ℝ) ^ Δ * mass P / Fintype.card σ) :
    dev P (fun ω => E (X ω) (S ω)) (fun ω => (S ω, V ω)) ≤ (2 : ℝ) ^ Δ * ε * mass P := by
  set M := mass P with hMdef
  by_cases hM : M = 0
  · have := dev_le_mass hP (fun ω => E (X ω) (S ω)) (fun ω => (S ω, V ω))
    have hε : 0 ≤ (2 : ℝ) ^ Δ * ε * M := by rw [hM, mul_zero]
    linarith
  have hM0 : 0 < M := lt_of_le_of_ne (mass_nonneg hP) (Ne.symm hM)
  have hρ : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have hσ : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set q : σ → ρ → ℝ := fun s o => (∑ x, if E x s = o then law P X x else 0) / M with hq
  set l : σ × γ → ℝ := fun sv => law P (fun ω => (S ω, V ω)) sv with hl
  have h1 : ∀ o s v, law P (fun ω => (E (X ω) (S ω), (S ω, V ω))) (o, (s, v)) =
      q s o * l (s, v) := by
    intro o s v
    rw [law_ext_pair, hq, hl, div_mul_eq_mul_div, sum_mul, eq_div_iff hM]
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · exact hI x (s, v)
    · simp
  set A : σ → ℝ := fun s => ∑ o, |q s o - 1 / Fintype.card ρ| with hA
  have hq1 : ∀ s, ∑ o, q s o = 1 := by
    intro s
    rw [hq]; simp only
    rw [← sum_div, sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    rw [sum_law]; exact div_self hM
  have hq0 : ∀ s o, 0 ≤ q s o := fun s o =>
    div_nonneg (sum_nonneg fun x _ => by split_ifs <;> simp [law_nonneg hP X x]) hM0.le
  have hA2 : ∀ s, A s ≤ 2 := by
    intro s
    calc A s ≤ ∑ o, (q s o + 1 / Fintype.card ρ) :=
          sum_le_sum fun o _ => (abs_sub _ _).trans (by
            rw [abs_of_nonneg (hq0 s o), abs_of_nonneg (by positivity)])
      _ = 2 := by
          rw [sum_add_distrib, hq1, sum_const, card_univ, nsmul_eq_mul]; field_simp; norm_num
  have hA0 : ∀ s, 0 ≤ A s := fun s => sum_nonneg fun o _ => abs_nonneg _
  -- the extractor, applied to the law of `X`
  have hext : (1 / 2) * ∑ s, A s / Fintype.card σ ≤ ε := by
    have := hE (fun x => law P X x / M) (fun x => div_nonneg (law_nonneg hP X x) hM0.le)
      (by rw [← sum_div, sum_law]; exact div_self hM)
      (fun x => by rw [div_le_iff₀ hM0]; exact hX x)
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [hA, sum_div]
    refine sum_congr rfl fun o _ => ?_
    rw [show |q s o - 1 / (Fintype.card ρ : ℝ)| / Fintype.card σ =
        |(q s o - 1 / (Fintype.card ρ : ℝ)) / Fintype.card σ| by rw [abs_div, abs_of_pos hσ]]
    congr 1
    have : (∑ x, if E x s = o then law P X x / M * (1 / (Fintype.card σ : ℝ)) else 0) =
        (∑ x, if E x s = o then law P X x else 0) / M * (1 / (Fintype.card σ : ℝ)) := by
      rw [sum_div, sum_mul]; exact sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [this, hq]; ring
  -- the distance, as an average of `A`
  have hdev : dev P (fun ω => E (X ω) (S ω)) (fun ω => (S ω, V ω)) =
      (1 / 2) * ∑ s, law P S s * A s := by
    unfold dev
    congr 1
    rw [sum_comm]
    simp_rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [← law_fst P S V s, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [hA, mul_sum]
    refine sum_congr rfl fun o _ => ?_
    rw [h1]
    have hl0 : 0 ≤ l (s, v) := law_nonneg hP _ _
    rw [show l (s, v) = law P (fun ω => (S ω, V ω)) (s, v) from rfl] at hl0 ⊢
    rw [← abs_of_nonneg hl0, ← abs_mul, abs_of_nonneg hl0]
    congr 1; ring
  rw [hdev]
  have h2 : ∑ s, law P S s * A s ≤ ∑ s, ((2 : ℝ) ^ Δ * M / Fintype.card σ) * A s :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hS s) (hA0 s)
  have h3 : (1 / 2) * ∑ s, ((2 : ℝ) ^ Δ * M / Fintype.card σ) * A s =
      (2 : ℝ) ^ Δ * M * ((1 / 2) * ∑ s, A s / Fintype.card σ) := by
    rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun s _ => by ring
  calc (1 / 2) * ∑ s, law P S s * A s
      ≤ (1 / 2) * ∑ s, ((2 : ℝ) ^ Δ * M / Fintype.card σ) * A s := by linarith
    _ = (2 : ℝ) ^ Δ * M * ((1 / 2) * ∑ s, A s / Fintype.card σ) := h3
    _ ≤ (2 : ℝ) ^ Δ * M * ε := mul_le_mul_of_nonneg_left hext (by positivity)
    _ = (2 : ℝ) ^ Δ * ε * M := by ring

end Prob
