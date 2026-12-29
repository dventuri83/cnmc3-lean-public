/-
# Strong seeded extractors applied on a fibre

`IsSExt E k ε` is the strong seeded extractor of [Li23, Def. 2.7] (the same displayed sum as
`Cnmc.Explicit.IsSeededExt`). `dev_ext`: if `X` is independent of the seed `S` and of the side
information `V`, `H∞(X) ≥ k`, and `S` is only `δ`-close to uniform, then
`(Ext(X, S) ≈_{ε + δ} U) | (S, V)`.
-/
import Pseudorandom.Prob.Indep

open Finset

namespace Prob

variable {Ω β σ ρ γ : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
  [Fintype ρ] [DecidableEq ρ] [Fintype γ] [DecidableEq γ]

/-- A strong seeded `(k, ε)`-extractor [Li23, Def. 2.7]. -/
def IsSExt (E : β → σ → ρ) (k ε : ℝ) : Prop :=
  ∀ PX : β → ℝ, (∀ x, 0 ≤ PX x) → ∑ x, PX x = 1 → (∀ x, PX x ≤ (2 : ℝ) ^ (-k)) →
    (1 / 2) * ∑ s : σ, ∑ o : ρ,
      |(∑ x, if E x s = o then PX x * (1 / (Fintype.card σ : ℝ)) else 0) -
        1 / (Fintype.card ρ : ℝ) * (1 / (Fintype.card σ : ℝ))| ≤ ε

/-- Distance of `S` from uniform, unconditioned. -/
noncomputable def sdU (P : Ω → ℝ) (S : Ω → σ) : ℝ :=
  (1 / 2) * ∑ s, |law P S s - mass P / Fintype.card σ|

lemma law_ext_pair (P : Ω → ℝ) (E : β → σ → ρ) (X : Ω → β) (S : Ω → σ) (V : Ω → γ) (o : ρ)
    (s : σ) (v : γ) :
    law P (fun ω => (E (X ω) (S ω), (S ω, V ω))) (o, (s, v)) =
      ∑ x, if E x s = o then law P (fun ω => (X ω, (S ω, V ω))) (x, (s, v)) else 0 := by
  unfold law
  rw [show (∑ x, if E x s = o then ∑ ω, (if (X ω, (S ω, V ω)) = (x, (s, v)) then P ω else 0)
      else 0) = ∑ x, ∑ ω, (if E x s = o then
        (if (X ω, (S ω, V ω)) = (x, (s, v)) then P ω else 0) else 0) from
      sum_congr rfl fun x _ => by split_ifs <;> simp, sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : S ω = s ∧ V ω = v
  · rw [sum_eq_single (X ω)]
    · by_cases he : E (X ω) s = o <;> simp [he, h.1, h.2]
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  · rw [if_neg (by simp only [Prod.ext_iff]; tauto)]
    refine (sum_eq_zero fun x _ => ?_).symm
    split_ifs with h1 h2 <;> try rfl
    simp only [Prod.ext_iff] at h2; exact absurd ⟨h2.2.1, h2.2.2⟩ h

lemma sdU_nonneg (P : Ω → ℝ) (S : Ω → σ) : 0 ≤ sdU P S := by unfold sdU; positivity

/-- A strong seeded extractor on a source independent of the seed and of the side information:
`(Ext(X, S) ≈_{ε + δ} U) | (S, V)` where `δ` is the distance of `S` from uniform. -/
theorem dev_ext [Nonempty ρ] [Nonempty σ] [Nonempty β] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {E : β → σ → ρ} {k ε : ℝ} (hE : IsSExt E k ε) {X : Ω → β} {S : Ω → σ} {V : Ω → γ}
    (hI : Indep P X (fun ω => (S ω, V ω))) (hX : MinEnt P X k) :
    dev P (fun ω => E (X ω) (S ω)) (fun ω => (S ω, V ω)) ≤ ε * mass P + sdU P S := by
  set M := mass P with hMdef
  by_cases hM : M = 0
  · have := dev_le_mass hP (fun ω => E (X ω) (S ω)) (fun ω => (S ω, V ω))
    have := sdU_nonneg P S
    have hε : 0 ≤ ε * M := by rw [hM, mul_zero]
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
  have hsplit : ∑ s, law P S s * A s =
      ∑ s, (M / Fintype.card σ) * A s + ∑ s, (law P S s - M / Fintype.card σ) * A s := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
  have hpart1 : (1 / 2) * ∑ s, (M / Fintype.card σ) * A s ≤ ε * M := by
    have : (1 / 2) * ∑ s, (M / Fintype.card σ) * A s = M * ((1 / 2) * ∑ s, A s / Fintype.card σ) := by
      rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun s _ => by ring
    rw [this, mul_comm ε]; exact mul_le_mul_of_nonneg_left hext hM0.le
  have hpart2 : (1 / 2) * ∑ s, (law P S s - M / Fintype.card σ) * A s ≤ sdU P S := by
    unfold sdU
    -- `a A ≤ |a| + a` for `0 ≤ A ≤ 2`, and the `a` sum to zero
    have h0 : ∑ s, (law P S s - M / Fintype.card σ) = 0 := by
      rw [sum_sub_distrib, sum_law, sum_const, card_univ, nsmul_eq_mul]; field_simp; rw [hMdef]; unfold mass; ring
    have : ∑ s, (law P S s - M / Fintype.card σ) * A s ≤
        ∑ s, (|law P S s - M / Fintype.card σ| + (law P S s - M / Fintype.card σ)) :=
      sum_le_sum fun s _ => by
        rcases le_or_gt 0 (law P S s - M / Fintype.card σ) with ha | ha
        · rw [abs_of_nonneg ha]; nlinarith [hA2 s]
        · rw [abs_of_neg ha]; nlinarith [hA0 s]
    rw [sum_add_distrib, h0, add_zero] at this
    linarith
  rw [hsplit, mul_add]
  linarith

end Prob
