/-
# Uniform labels: concentration of the label counts (event (G4))

For a uniform labelling and a fixed set `S` of messages, the set of the points with a label in `S`
contains each point independently with probability `|S|/|M|` (`sum_lab_eq_Pr`). Hence the number of
these points in a fixed set is binomial, and we apply the Bernstein inequality `bernstein`, as in the
paper.
-/
import CnmcLean.ThreeState.RandomSet

open Finset

namespace Cnmc

namespace ThreeState

variable {β M : Type*} [Fintype β] [DecidableEq β] [Fintype M] [DecidableEq M]

/-- The number of the labellings for which exactly the points of `A` have a label in `S`. -/
lemma card_lab_fiber (S : Finset M) (A : Finset β) :
    (univ.filter fun lab : β → M => univ.filter (fun x => lab x ∈ S) = A).card =
      S.card ^ A.card * (Fintype.card M - S.card) ^ (Fintype.card β - A.card) := by
  have h : (univ.filter fun lab : β → M => univ.filter (fun x => lab x ∈ S) = A) =
      Fintype.piFinset fun x => if x ∈ A then S else Sᶜ := by
    ext lab
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
    refine forall_congr' fun x => ?_
    by_cases hx : x ∈ A <;> simp [hx]
  rw [h, Fintype.card_piFinset]
  have h2 : ∀ x, (if x ∈ A then S else Sᶜ).card =
      if x ∈ A then S.card else Fintype.card M - S.card := by
    intro x; split_ifs <;> simp [Finset.card_compl]
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · congr 1; ext x; simp
  · rw [← Finset.card_compl]; congr 1; ext x; simp

open scoped Classical in
/-- The set of the points with a label in `S` is a `|S|/|M|`-random set. -/
lemma sum_lab_eq_Pr [Nonempty M] (S : Finset M) (P : Finset β → Prop) :
    (∑ lab : β → M, if P (univ.filter fun x => lab x ∈ S) then (1 : ℝ) else 0) =
      Pr ((S.card : ℝ) / Fintype.card M) P * (Fintype.card M : ℝ) ^ Fintype.card β := by
  have hK : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  rw [← Finset.sum_fiberwise (s := univ) (g := fun lab : β → M => univ.filter fun x => lab x ∈ S),
    Pr, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  have h1 : ∀ lab ∈ univ.filter (fun lab : β → M => univ.filter (fun x => lab x ∈ S) = A),
      (if P (univ.filter fun x => lab x ∈ S) then (1 : ℝ) else 0) = if P A then 1 else 0 := by
    intro lab hlab; rw [(Finset.mem_filter.1 hlab).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_lab_fiber, nsmul_eq_mul]
  split_ifs
  · have hA : A.card + (Fintype.card β - A.card) = Fintype.card β :=
      Nat.add_sub_cancel' (Finset.card_le_univ A)
    have e1 : (S.card : ℝ) / Fintype.card M * Fintype.card M = S.card := div_mul_cancel₀ _ hK.ne'
    rw [wt]
    conv_rhs => rw [← hA, pow_add]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (Finset.card_le_univ S), hA]
    rw [show ((S.card : ℝ) / Fintype.card M) ^ A.card * (1 - (S.card : ℝ) / Fintype.card M) ^
          (Fintype.card β - A.card) * ((Fintype.card M : ℝ) ^ A.card *
          (Fintype.card M : ℝ) ^ (Fintype.card β - A.card)) =
        ((S.card : ℝ) / Fintype.card M * Fintype.card M) ^ A.card *
          ((1 - (S.card : ℝ) / Fintype.card M) * Fintype.card M) ^ (Fintype.card β - A.card) by
      rw [mul_pow, mul_pow]; ring]
    rw [sub_mul, e1, one_mul, mul_one]
  · simp

open scoped Classical in
/-- Lemma D.2 (`bernstein`) for the labels: for a fixed set `X` of points and a fixed set `S` of
messages, the number of the points of `X` with a label in `S` has mean `ν = |X||S|/|M|`, and it
deviates from `ν` by more than `δ'ν + Λ'` with probability at most `2 exp(-δ'Λ'/3)`. -/
theorem lab_tail [Nonempty M] (X : Finset β) (S : Finset M) {d L : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hL : 0 ≤ L) :
    (∑ lab : β → M, if d * ((S.card : ℝ) / Fintype.card M * X.card) + L <
        |((X.filter (fun x => lab x ∈ S)).card : ℝ) - (S.card : ℝ) / Fintype.card M * X.card|
          then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(d * L / 3)) * (Fintype.card M : ℝ) ^ Fintype.card β := by
  have hK : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hS : (S.card : ℝ) ≤ Fintype.card M := by exact_mod_cast Finset.card_le_univ S
  have hb := bernstein (p := (S.card : ℝ) / Fintype.card M) (by positivity) ((div_le_one hK).2 hS) X
    (L := L) hd hd1 hL
  have e := sum_lab_eq_Pr (β := β) S (fun A => d * ((S.card : ℝ) / Fintype.card M * X.card) + L <
    |((A ∩ X).card : ℝ) - (S.card : ℝ) / Fintype.card M * X.card|)
  have hset : ∀ lab : β → M, (univ.filter fun x => lab x ∈ S) ∩ X = X.filter fun x => lab x ∈ S := by
    intro lab; ext x; simp [and_comm]
  simp only [hset] at e
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- The imbalance is the maximum of `|s(S)|` over the sets `S` of at most `|M|/2` messages, where
`s(S)` is the number of the points of `Y` with a label in `S`, minus `|Y||S|/|M|` (proof of
Lemma D.7, event (G4)). Here is the inequality that we need. -/
lemma imb_le_of_sets [Nonempty M] (Y : Finset β) (lab : β → M) {D : ℝ}
    (h : ∀ S : Finset M, 2 * S.card ≤ Fintype.card M →
      |((Y.filter (fun x => lab x ∈ S)).card : ℝ) - (S.card : ℝ) / Fintype.card M * Y.card| ≤ D) :
    1 / 2 * ∑ m : M, |((Y.filter (fun x => lab x = m)).card : ℝ) - Y.card / Fintype.card M| ≤ D := by
  classical
  have hK : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  set s : M → ℝ := fun m => ((Y.filter (fun x => lab x = m)).card : ℝ) - Y.card / Fintype.card M
  -- `s` is additive
  have hs : ∀ S : Finset M, ∑ m ∈ S, s m =
      ((Y.filter (fun x => lab x ∈ S)).card : ℝ) - (S.card : ℝ) / Fintype.card M * Y.card := by
    intro S
    have h1 : (Y.filter (fun x => lab x ∈ S)).card = ∑ m ∈ S, (Y.filter (fun x => lab x = m)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := lab) (t := S)
        (fun x hx => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2)]
      refine Finset.sum_congr rfl fun m hm => ?_
      congr 1; ext x; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hm⟩, h.2⟩⟩
    simp only [s]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h1]
    push_cast; ring
  have h0 : ∑ m, s m = 0 := by
    rw [hs univ, Finset.card_univ, div_self hK.ne']; simp
  set P := univ.filter (fun m : M => 0 ≤ s m)
  have h1 : ∑ m ∈ P, s m + ∑ m ∈ Pᶜ, s m = 0 := by rw [Finset.sum_add_sum_compl, h0]
  have h2 : ∑ m, |s m| = ∑ m ∈ P, s m - ∑ m ∈ Pᶜ, s m := by
    rw [← Finset.sum_add_sum_compl P, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun m hm => abs_of_nonneg (Finset.mem_filter.1 hm).2
    · refine Finset.sum_congr rfl fun m hm => abs_of_nonpos ?_
      by_contra hc
      exact Finset.mem_compl.1 hm (Finset.mem_filter.2 ⟨mem_univ _, (not_le.1 hc).le⟩)
  change 1 / 2 * ∑ m, |s m| ≤ D
  have hc := Finset.card_add_card_compl P
  rcases le_total (2 * P.card) (Fintype.card M) with h3 | h3
  · have := (abs_le.1 (h P h3)).2
    rw [← hs] at this; linarith
  · have := (abs_le.1 (h Pᶜ (by omega))).1
    rw [← hs] at this; linarith

end ThreeState

end Cnmc
