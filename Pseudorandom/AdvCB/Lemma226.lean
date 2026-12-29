/-
# [Li23, Lemma 2.26] in count form

Let `Y` be uniform on a set `U` and let `e(Y) = (Z, Z')` be a pair with `(Z, Z') ≈_{ε'} (U_O, Z')`.
If `V ⊆ U` has `|U| ≤ D|V|`, then, conditioned on `Y ∈ V`, the pair is close to a pair in which `Z`
has high min-entropy given `Z'`. We prove it in the form used by the measure version of
[Li23, Definition 4.1] (`Defs.lean`): there is a part `G ⊆ V` with
`|V \ G| ≤ (η + 8Dε')|V|` on which the count bound
`#{y ∈ G : e y = (o, o')} ≤ θ · #{y ∈ G : (e y).2 = o'}` holds with `θ = 4D/(η|O|)`, i.e.
`H∞(Z | Z' = o') ≥ log|O| - log D - log(1/η) - 2` on `G`.

The proof follows [Li23]: the values `o'` with `Pr[Z' = o' | V] < η Pr[Z' = o']` are removed (the
set `B` of [Li23]), and so are the cells `(o, o')` that are too heavy; their mass is bounded by the
distance of `(Z, Z')` from `(U_O, Z')`. [Li23] bounds the conditional probabilities directly and
moves to a nearby distribution; we remove the heavy cells instead (a sub-measure of the conditioned
law), which gives the count form.
-/
import Pseudorandom.AdvCB.Defs

open Finset

namespace AdvCB

section Piece

variable {Y O : Type*} [Fintype O] [DecidableEq O]

lemma card_filter_eq_sum (T : Finset Y) (e : Y → O × O) (Q : O × O → Prop) [DecidablePred Q] :
    (#(T.filter fun y => Q (e y)) : ℝ) =
      ∑ o', ∑ o, if Q (o, o') then (#(T.filter fun y => e y = (o, o')) : ℝ) else 0 := by
  rw [card_eq_sum_card_fiberwise (f := e) (t := univ) (fun _ _ => mem_univ _), Nat.cast_sum,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun o' _ => sum_congr rfl fun o _ => ?_
  rw [filter_filter]
  split_ifs with hQ
  · congr 2; ext y; simp only [mem_filter]; constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hQ, h2⟩
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro y - ⟨h1, h2⟩; exact hQ (h2 ▸ h1)

lemma card_snd_eq_sum (T : Finset Y) (e : Y → O × O) (o' : O) :
    (#(T.filter fun y => (e y).2 = o') : ℝ) = ∑ o, (#(T.filter fun y => e y = (o, o')) : ℝ) := by
  rw [card_filter_eq_sum T e (fun p => p.2 = o')]
  rw [sum_eq_single o']
  · simp
  · intro b _ hb; exact sum_eq_zero fun o _ => by simp [hb]
  · simp

variable [DecidableEq Y]

/-- [Li23, Lemma 2.26], count form (see the header). -/
theorem piece_lemma (U V : Finset Y) (hVU : V ⊆ U) (e : Y → O × O) {D η ε' : ℝ} (hη : 0 < η)
    (hD : 0 < D) (hUV : (#U : ℝ) ≤ D * #V)
    (hext : ∑ o, ∑ o', |(#(U.filter fun y => e y = (o, o')) : ℝ) -
        1 / (Fintype.card O : ℝ) * #(U.filter fun y => (e y).2 = o')| ≤ 2 * ε' * #U) :
    ∃ G ⊆ V, CntBound G e (4 * D / (η * Fintype.card O)) ∧
      (#V : ℝ) - #G ≤ (η + 8 * D * ε') * #V := by
  classical
  set nO : ℝ := (Fintype.card O : ℝ) with hnO_def
  set n : O → O → ℝ := fun o o' => #(V.filter fun y => e y = (o, o'))
  set N : O → O → ℝ := fun o o' => #(U.filter fun y => e y = (o, o'))
  set n2 : O → ℝ := fun o' => #(V.filter fun y => (e y).2 = o')
  set N2 : O → ℝ := fun o' => #(U.filter fun y => (e y).2 = o')
  set θ' : ℝ := D / (η * nO)
  by_cases hU0 : (#U : ℝ) = 0
  · have hV : V = ∅ := by
      rw [Nat.cast_eq_zero, card_eq_zero] at hU0; exact subset_empty.1 (hU0 ▸ hVU)
    refine ⟨∅, empty_subset _, fun o o' => by simp, by simp [hV]⟩
  have hU : (0 : ℝ) < #U := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hU0)
  have hnO : (0 : ℝ) < nO := by
    have : Nonempty O := by
      obtain ⟨y, -⟩ := card_pos.1 (by exact_mod_cast hU : 0 < #U); exact ⟨(e y).1⟩
    rw [hnO_def]; exact_mod_cast Fintype.card_pos
  have hn0 : ∀ o o', 0 ≤ n o o' := fun _ _ => Nat.cast_nonneg _
  have hnN : ∀ o o', n o o' ≤ N o o' := fun o o' => by
    simp only [n, N]; exact_mod_cast card_le_card (filter_subset_filter _ hVU)
  have hn2 : ∀ o', n2 o' = ∑ o, n o o' := fun o' => card_snd_eq_sum V e o'
  have hN2 : ∀ o', N2 o' = ∑ o, N o o' := fun o' => card_snd_eq_sum U e o'
  have hN2s : ∑ o', N2 o' = #U := by
    have := card_filter_eq_sum U e (fun _ => True)
    simp only [if_true, filter_true_of_mem (fun x _ => trivial)] at this
    rw [this, sum_congr rfl fun o' _ => (hN2 o').symm]
  -- heavy cells, removed mass, bad values
  set heavy : O → O → Prop := fun o o' => 2 * θ' * n2 o' < n o o'
  set rem : O → ℝ := fun o' => ∑ o, if heavy o o' then n o o' else 0
  set Abad : O → Prop := fun o' => (#U : ℝ) * n2 o' < η * #V * N2 o'
  set good : O → Prop := fun o' => ¬ Abad o' ∧ rem o' ≤ n2 o' / 2
  set K : O × O → Prop := fun p => good p.2 ∧ ¬ heavy p.1 p.2
  set G := V.filter fun y => K (e y)
  -- (F2) a heavy cell of a value that is not bad is far from uniform
  have hF2 : ∀ o', ¬ Abad o' → rem o' ≤ 2 * ∑ o, |N o o' - 1 / nO * N2 o'| := by
    intro o' hA
    simp only [Abad, not_lt] at hA
    rw [mul_sum]
    refine sum_le_sum fun o _ => ?_
    split_ifs with hh
    · simp only [heavy] at hh
      have hθ : 1 / nO * N2 o' ≤ θ' * n2 o' := by
        by_cases hV0 : (#V : ℝ) = 0
        · have hz2 : n2 o' = 0 := by
            simp only [n2]; rw [Nat.cast_eq_zero, card_eq_zero]
            rw [Nat.cast_eq_zero, card_eq_zero] at hV0; simp [hV0]
          have hz : n o o' = 0 := by
            simp only [n]; rw [Nat.cast_eq_zero, card_eq_zero]
            rw [Nat.cast_eq_zero, card_eq_zero] at hV0; simp [hV0]
          exfalso; rw [hz2, hz, mul_zero] at hh; exact lt_irrefl _ hh
        have hV : (0 : ℝ) < #V := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hV0)
        have h1 : η * N2 o' ≤ D * n2 o' := by
          have h2 : (#U : ℝ) * n2 o' ≤ D * #V * n2 o' :=
            mul_le_mul_of_nonneg_right hUV (Nat.cast_nonneg _)
          nlinarith
        simp only [θ']
        rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div,
          div_le_div_iff₀ hnO (by positivity)]
        have := mul_le_mul_of_nonneg_right h1 hnO.le
        nlinarith
      have := hnN o o'
      have h3 : n o o' ≤ 2 * (N o o' - 1 / nO * N2 o') := by linarith
      exact h3.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    · exact mul_nonneg (by norm_num) (abs_nonneg _)
  have hrem0 : ∀ o', 0 ≤ rem o' := fun o' => sum_nonneg fun o _ => by
    split_ifs
    · exact hn0 o o'
    · exact le_rfl
  have hsplit : ∀ o', ∑ o, (if heavy o o' then 0 else n o o') = n2 o' - rem o' := by
    intro o'
    have h1 : ∑ o, (if heavy o o' then 0 else n o o') +
        ∑ o, (if heavy o o' then n o o' else 0) = ∑ o, n o o' := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun o _ => by split_ifs <;> simp
    have h2 := hn2 o'
    simp only [rem]
    linarith
  -- (F3) the counts on `G`
  have hG1 : ∀ o o', (#(G.filter fun y => e y = (o, o')) : ℝ) = if K (o, o') then n o o' else 0 := by
    intro o o'
    simp only [G, filter_filter]
    split_ifs with hK
    · simp only [n]; congr 2; ext y; simp only [mem_filter]; constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hK, h2⟩
    · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      rintro y - ⟨h1, h2⟩; exact hK (h2 ▸ h1)
  have hG2 : ∀ o', (#(G.filter fun y => (e y).2 = o') : ℝ) = if good o' then n2 o' - rem o' else 0 := by
    intro o'
    rw [card_snd_eq_sum G e o']
    simp_rw [hG1]
    split_ifs with hg
    · rw [← hsplit o']; exact sum_congr rfl fun o _ => by simp only [K, hg, true_and]; split_ifs <;> rfl
    · exact sum_eq_zero fun o _ => by simp [K, hg]
  have hθ'0 : 0 ≤ θ' := by positivity
  refine ⟨G, filter_subset _ _, fun o o' => ?_, ?_⟩
  · by_cases hK : K (o, o')
    · rw [hG1, hG2, if_pos hK, if_pos hK.1]
      have h1 : n o o' ≤ 2 * θ' * n2 o' := not_lt.1 hK.2
      have h2 := hK.1.2
      have h4 : 4 * D / (η * nO) = 4 * θ' := by simp only [θ']; ring
      rw [h4]
      nlinarith
    · rw [hG1, if_neg hK]; positivity
  · -- (F4) the removed mass
    have hVG : (#V : ℝ) - #G = #(V.filter fun y => ¬ K (e y)) := by
      have h := card_filter_add_card_filter_not (s := V) (fun y => K (e y))
      have h' : (#G : ℝ) + #(V.filter fun y => ¬ K (e y)) = #V := by exact_mod_cast h
      linarith
    rw [hVG, card_filter_eq_sum V e (fun p => ¬ K p)]
    have hper : ∀ o', ∑ o, (if ¬ K (o, o') then n o o' else 0) ≤
        (if Abad o' then n2 o' else 0) + 2 * (if Abad o' then 0 else rem o') := by
      intro o'
      by_cases hg : good o'
      · have hA : ¬ Abad o' := hg.1
        rw [if_neg hA, if_neg hA, zero_add]
        calc _ = rem o' := sum_congr rfl fun o _ => by simp only [K, hg, true_and, not_not]
          _ ≤ _ := by linarith [hrem0 o']
      · have hall : ∑ o, (if ¬ K (o, o') then n o o' else 0) = n2 o' := by
          rw [hn2]; exact sum_congr rfl fun o _ => by simp [K, hg]
        rw [hall]
        by_cases hA : Abad o'
        · rw [if_pos hA, if_pos hA]; simp
        · rw [if_neg hA, if_neg hA, zero_add]
          have : ¬ rem o' ≤ n2 o' / 2 := fun h => hg ⟨hA, h⟩
          linarith
    have hε0 : 0 ≤ ε' := by
      have : 0 ≤ 2 * ε' * #U := (sum_nonneg fun o _ => sum_nonneg fun o' _ => abs_nonneg _).trans hext
      nlinarith
    have hAsum : ∑ o', (if Abad o' then n2 o' else 0) ≤ η * #V := by
      calc _ ≤ ∑ o', η * #V * N2 o' / #U := sum_le_sum fun o' _ => by
            split_ifs with hA
            · rw [le_div_iff₀ hU]; simp only [Abad] at hA; linarith
            · exact div_nonneg (mul_nonneg (mul_nonneg hη.le (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)) hU.le
        _ = η * #V := by rw [← sum_div, ← mul_sum, hN2s, mul_div_assoc, div_self hU0, mul_one]
    have hRsum : ∑ o', 2 * (if Abad o' then 0 else rem o') ≤ 8 * D * ε' * #V := by
      calc _ ≤ ∑ o', 4 * ∑ o, |N o o' - 1 / nO * N2 o'| := sum_le_sum fun o' _ => by
            split_ifs with hA
            · simp only [mul_zero]; positivity
            · linarith [hF2 o' hA]
        _ = 4 * ∑ o, ∑ o', |N o o' - 1 / nO * N2 o'| := by rw [← mul_sum, sum_comm]
        _ ≤ 4 * (2 * ε' * #U) := mul_le_mul_of_nonneg_left hext (by norm_num)
        _ ≤ 8 * D * ε' * #V := by nlinarith
    calc _ ≤ ∑ o', ((if Abad o' then n2 o' else 0) + 2 * (if Abad o' then 0 else rem o')) :=
          sum_le_sum fun o' _ => hper o'
      _ ≤ _ := by rw [sum_add_distrib]; nlinarith

end Piece

end AdvCB
