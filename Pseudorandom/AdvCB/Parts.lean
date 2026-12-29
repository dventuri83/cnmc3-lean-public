/-
# Tools for the parts in the proof of [Li23, Lemma 4.2]

* `cntBound_union`, `cntBound_mono`, `cntBound_map`: the count bound of `Defs.lean` is preserved by
  disjoint unions, by a larger `θ`, and by an injective relabelling of the row values;
* `light_part`: if every cell `(o, o')` of a set `T` has at most `c` points, then the values `o'`
  with fewer than `c/θ` points can be removed, at a cost of at most `|O| c/θ` points, and the rest
  satisfies the count bound with `θ`. This is the use of [Li23, Lemma 2.24] in the proof of
  Lemma 4.2 (the rows `i ≤ ℓ`).
-/
import Pseudorandom.AdvCB.Lemma226

open Finset

namespace AdvCB

section Parts

variable {Y O : Type*} [Fintype O] [DecidableEq O] [DecidableEq Y]

lemma cntBound_union {G1 G2 : Finset Y} {e : Y → O × O} {θ : ℝ} (h : Disjoint G1 G2)
    (h1 : CntBound G1 e θ) (h2 : CntBound G2 e θ) : CntBound (G1 ∪ G2) e θ := by
  intro o o'
  have hd : ∀ (Q : Y → Prop) [DecidablePred Q],
      (#((G1 ∪ G2).filter Q) : ℝ) = #(G1.filter Q) + #(G2.filter Q) := by
    intro Q _
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h), Nat.cast_add]
  rw [hd, hd]
  linarith [h1 o o', h2 o o']

lemma cntBound_mono {G : Finset Y} {e : Y → O × O} {θ θ' : ℝ} (h : CntBound G e θ)
    (hθ : θ ≤ θ') : CntBound G e θ' := fun o o' =>
  (h o o').trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _))

lemma cntBound_congr {G : Finset Y} {e e' : Y → O × O} {θ : ℝ} (h : CntBound G e θ)
    (he : ∀ y ∈ G, e' y = e y) : CntBound G e' θ := by
  intro o o'
  have h1 : G.filter (fun y => e' y = (o, o')) = G.filter (fun y => e y = (o, o')) :=
    filter_congr fun y hy => by rw [he y hy]
  have h2 : G.filter (fun y => (e' y).2 = o') = G.filter (fun y => (e y).2 = o') :=
    filter_congr fun y hy => by rw [he y hy]
  rw [h1, h2]; exact h o o'

lemma cntBound_empty (e : Y → O × O) (θ : ℝ) : CntBound (∅ : Finset Y) e θ := fun o o' => by simp

lemma cntBound_map {R : Type*} [DecidableEq R] {G : Finset Y} {e : Y → O × O} {e' : Y → R × R}
    {θ : ℝ} (hθ : 0 ≤ θ) (h : CntBound G e θ) (emb : O → R) (hemb : Function.Injective emb)
    (he : ∀ y ∈ G, e' y = (emb (e y).1, emb (e y).2)) : CntBound G e' θ := by
  intro u u'
  by_cases hu : (∃ o, emb o = u) ∧ (∃ o', emb o' = u')
  · obtain ⟨⟨o, rfl⟩, ⟨o', rfl⟩⟩ := hu
    have h1 : G.filter (fun y => e' y = (emb o, emb o')) = G.filter (fun y => e y = (o, o')) := by
      ext y; simp only [mem_filter, and_congr_right_iff]; intro hy
      rw [he y hy, Prod.mk.injEq, Prod.mk.injEq, hemb.eq_iff, hemb.eq_iff]
    have h2 : G.filter (fun y => (e' y).2 = emb o') = G.filter (fun y => (e y).2 = o') := by
      ext y; simp only [mem_filter, and_congr_right_iff]; intro hy
      rw [he y hy, hemb.eq_iff]
    rw [h1, h2]; exact h o o'
  · have : G.filter (fun y => e' y = (u, u')) = ∅ := by
      rw [filter_eq_empty_iff]
      intro y hy h'
      rw [he y hy, Prod.mk.injEq] at h'
      exact hu ⟨⟨_, h'.1⟩, ⟨_, h'.2⟩⟩
    rw [this, card_empty, Nat.cast_zero]
    exact mul_nonneg hθ (Nat.cast_nonneg _)

/-- The light rows (see the header). -/
theorem light_part (T : Finset Y) (e : Y → O × O) {c θ : ℝ} (hθ : 0 < θ) (hc0 : 0 ≤ c)
    (hc : ∀ o o', (#(T.filter fun y => e y = (o, o')) : ℝ) ≤ c) :
    ∃ G ⊆ T, CntBound G e θ ∧ (#T : ℝ) - #G ≤ Fintype.card O * c / θ := by
  classical
  set n2 : O → ℝ := fun o' => #(T.filter fun y => (e y).2 = o')
  set G := T.filter fun y => c ≤ θ * n2 (e y).2
  refine ⟨G, filter_subset _ _, fun o o' => ?_, ?_⟩
  · by_cases hg : c ≤ θ * n2 o'
    · have h1 : G.filter (fun y => e y = (o, o')) = T.filter (fun y => e y = (o, o')) := by
        ext y; simp only [G, mem_filter]; constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hg⟩, h2⟩
      have h2 : G.filter (fun y => (e y).2 = o') = T.filter (fun y => (e y).2 = o') := by
        ext y; simp only [G, mem_filter]; constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hg⟩, h2⟩
      rw [h1, h2]; exact (hc o o').trans hg
    · have : G.filter (fun y => e y = (o, o')) = ∅ := by
        rw [filter_eq_empty_iff]
        intro y hy h'
        simp only [G, mem_filter] at hy
        rw [h'] at hy; exact hg hy.2
      rw [this, card_empty, Nat.cast_zero]
      exact mul_nonneg hθ.le (Nat.cast_nonneg _)
  · have hTG : (#T : ℝ) - #G = #(T.filter fun y => ¬ (c ≤ θ * n2 (e y).2)) := by
      have h := card_filter_add_card_filter_not (s := T) (fun y => c ≤ θ * n2 (e y).2)
      have h' : (#G : ℝ) + #(T.filter fun y => ¬ (c ≤ θ * n2 (e y).2)) = #T := by exact_mod_cast h
      linarith
    rw [hTG, card_filter_eq_sum T e (fun p => ¬ (c ≤ θ * n2 p.2))]
    calc _ ≤ ∑ o' : O, c / θ := sum_le_sum fun o' _ => by
          by_cases hg : c ≤ θ * n2 o'
          · simp only [hg, not_true_eq_false, if_false, sum_const_zero]; positivity
          · simp only [hg, not_false_eq_true, if_true]
            rw [← card_snd_eq_sum]
            exact (lt_div_iff₀' hθ).2 (not_le.1 hg) |>.le
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_assoc]

/-- The averaging step in the proof of [Li23, Claim 4.3]. If for every `x ∈ Ŝ` and every block `i`
the value `f(x)_i` lies in a set `W_i(x_i)` of at most `w` elements, then some blockwise function
`g = (g_1, …, g_ℓ)` agrees with `f` on at least `|Ŝ|/w^ℓ` points of `Ŝ`. [Li23] chooses every
`g_i(y)` uniformly in `W_i(y)`; we count the functions `φ` in the product of the sets `W_i(y)`. -/
theorem exists_blockwise {ℓ : ℕ} {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (Sh : Finset (Fin ℓ → B)) (f : (Fin ℓ → B) → (Fin ℓ → B)) (W : Fin ℓ → B → Finset B) {w : ℕ}
    (hW : ∀ x ∈ Sh, ∀ i, f x i ∈ W i (x i) ∧ #(W i (x i)) ≤ w) :
    ∃ g : Fin ℓ → B → B, (#Sh : ℝ) ≤ (w : ℝ) ^ ℓ * #(Sh.filter fun x => ∀ i, g i (x i) = f x i) := by
  classical
  obtain ⟨d⟩ := ‹Nonempty B›
  set W' : Fin ℓ × B → Finset B := fun k => if W k.1 k.2 = ∅ then {d} else W k.1 k.2
  have hW'ne : ∀ k, (W' k).Nonempty := fun k => by
    simp only [W']; split_ifs with h
    · exact singleton_nonempty d
    · exact nonempty_iff_ne_empty.2 h
  have hW'x : ∀ x ∈ Sh, ∀ i, W' (i, x i) = W i (x i) := fun x hx i => by
    simp only [W']; rw [if_neg (ne_empty_of_mem (hW x hx i).1)]
  set F := Fintype.piFinset W'
  have hFne : F.Nonempty := Fintype.piFinset_nonempty.2 hW'ne
  -- the count for one point
  have hcnt : ∀ x ∈ Sh, (#F : ℝ) ≤ (w : ℝ) ^ ℓ *
      #(F.filter fun φ => ∀ i, φ (i, x i) = f x i) := by
    intro x hx
    set Fk : Fin ℓ × B → B → ℝ := fun k v =>
      if k.2 = x k.1 then (if v = f x k.1 then 1 else 0) else 1
    have h1 : (#(F.filter fun φ => ∀ i, φ (i, x i) = f x i) : ℝ) =
        ∑ φ ∈ F, ∏ k, Fk k (φ k) := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun φ _ => ?_
      rw [Fintype.prod_prod_type]
      simp only [Fk]
      simp_rw [prod_ite_eq']
      simp only [mem_univ, if_true]
      split_ifs with h
      · simp [h]
      · push_neg at h
        obtain ⟨i, hi⟩ := h
        symm; exact prod_eq_zero (mem_univ i) (by simp [hi])
    have h2 : ∑ φ ∈ F, ∏ k, Fk k (φ k) = ∏ k, (if k.2 = x k.1 then 1 else (#(W' k) : ℝ)) := by
      rw [← Finset.prod_univ_sum]
      refine prod_congr rfl fun k _ => ?_
      simp only [Fk]
      split_ifs with hk
      · rw [sum_ite_eq']
        have : f x k.1 ∈ W' k := by
          obtain ⟨i, y⟩ := k; simp only at hk ⊢; subst hk; rw [hW'x x hx i]; exact (hW x hx i).1
        simp [this]
      · simp
    have h3 : (#F : ℝ) = ∏ k, (#(W' k) : ℝ) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
    have h4 : ∏ k : Fin ℓ × B, (if k.2 = x k.1 then (w : ℝ) else 1) = (w : ℝ) ^ ℓ := by
      rw [Fintype.prod_prod_type]
      simp_rw [prod_ite_eq']
      simp
    rw [h1, h2, h3, ← h4, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) fun k _ => ?_
    split_ifs with hk
    · obtain ⟨i, y⟩ := k; simp only at hk ⊢; subst hk
      rw [hW'x x hx i, mul_one]; exact_mod_cast (hW x hx i).2
    · rw [one_mul]
  -- double counting
  have hdc : ∑ φ ∈ F, (#(Sh.filter fun x => ∀ i, φ (i, x i) = f x i) : ℝ) =
      ∑ x ∈ Sh, (#(F.filter fun φ => ∀ i, φ (i, x i) = f x i) : ℝ) := by
    simp_rw [card_filter, Nat.cast_sum]
    rw [sum_comm]
  have hsum : ∑ φ ∈ F, (#Sh : ℝ) ≤
      ∑ φ ∈ F, (w : ℝ) ^ ℓ * #(Sh.filter fun x => ∀ i, φ (i, x i) = f x i) := by
    rw [← mul_sum, hdc, sum_const, nsmul_eq_mul, mul_sum]
    calc (#F : ℝ) * #Sh = ∑ x ∈ Sh, (#F : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun x hx => hcnt x hx
  obtain ⟨φ, -, hφ⟩ := exists_le_of_sum_le hFne hsum
  exact ⟨fun i y => φ (i, y), hφ⟩

end Parts

end AdvCB
