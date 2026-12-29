/-
# Splitting the weights along a non-malleable somewhere condenser

[Li23, proof of Lemma 5.1]: after fixing `(Y₁, Y₁')`, `V` is a function of the `X` side with
almost full min-entropy, so by Theorem 4.4 `(R, R') = (advSRcond(V, α), advSRcond(V', α'))` is
close to a convex combination of parts, in each of which some row `R_j` has min-entropy given
`R'_j`. Here the convex combination is a split of the weights: `P ≥ Σ_j P·h_j(A, Z)`, where
`h_j(A, Z)` is a function of the `A` side and of the conditioning, so the Markov chain
`A ↔ Z ↔ B` and the worst-case min-entropy of `B`-side variables pass to the parts
(`markov_mul`, `wme_mul`). This is done fibre by fibre in `Z`, with Theorem 4.4 applied to the
normalised law of `(V, V')` in each fibre (`nmsc_split`).
-/
import Pseudorandom.Li51.Wme
import Pseudorandom.AdvCB.Defs

open Finset AdvCB

namespace Prob

variable {Ω α ζ X Adv R : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype ζ]
  [DecidableEq ζ] [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] {t : ℕ}

/-- The law of a function of `T` under weights reweighted by a function of `T`. -/
lemma law_mul_fn {τ γ : Type} [Fintype τ] [DecidableEq τ] [DecidableEq γ] (P : Ω → ℝ)
    (T : Ω → τ) (H : τ → ℝ) (G : τ → γ) (y : γ) :
    law (fun ω => P ω * H (T ω)) (fun ω => G (T ω)) y =
      ∑ c, (if G c = y then H c else 0) * law P T c := by
  rw [sum_law_mul P T (fun c => if G c = y then H c else 0)]
  unfold law; refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> ring

lemma sum_law_fn {β γ : Type} [Fintype β] [DecidableEq β] [DecidableEq γ] (P : Ω → ℝ)
    (V : Ω → β) (Z : Ω → ζ) (f : β → γ) (w : γ) (z : ζ) :
    ∑ x, (if f x = w then law P (fun ω => (V ω, Z ω)) (x, z) else 0) =
      law P (fun ω => (f (V ω), Z ω)) (w, z) := by
  unfold law
  have e : ∀ x, (if f x = w then ∑ ω, (if (V ω, Z ω) = (x, z) then P ω else 0) else 0) =
      ∑ ω, (if f x = w then (if (V ω, Z ω) = (x, z) then P ω else 0) else 0) :=
    fun x => by split_ifs <;> simp
  simp only [e]; rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single (V ω)]
  · by_cases h1 : f (V ω) = w <;> by_cases h2 : Z ω = z <;> simp [h1, h2]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

lemma sum_law_pair_fst {β : Type} [Fintype β] [DecidableEq β] (P : Ω → ℝ) (V : Ω → β × β)
    (Z : Ω → ζ) (x : β) (z : ζ) :
    ∑ x', law P (fun ω => (V ω, Z ω)) ((x, x'), z) = law P (fun ω => ((V ω).1, Z ω)) (x, z) := by
  unfold law; rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single (V ω).2]
  · by_cases h1 : (V ω).1 = x <;> by_cases h2 : Z ω = z <;>
      simp [h1, h2, Prod.ext_iff]
  · intro x' _ hx'; simp [Prod.ext_iff, Ne.symm hx']
  · simp

/-- **Splitting along a non-malleable somewhere condenser.** If `(V, V') = gV(A, Z)` and `V` has
worst-case min-entropy `k` given `Z`, an `(k, θ = 2^{-k'}, ε)` non-malleable somewhere condenser
splits the weights into `t` parts `P·h_j(A, Z)` with `Σ_j h_j ≤ 1`, of total mass at least
`(1 - ε)·mass P`, such that in part `j` row `j` of `cond(V, α)` has worst-case min-entropy `k'`
given row `j` of `cond(V', α')` and `Z`. -/
theorem nmsc_split {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {Z : Ω → ζ}
    (gV : α → ζ → X × X) {cond : X → Adv → Fin t → R} {k θ ε k' : ℝ}
    (hC : IsNMSCond cond k θ ε) (hθ : θ = (2 : ℝ) ^ (-k')) {a a' : Adv} (ha : a ≠ a')
    (hV : WME P (fun ω => (gV (A ω) (Z ω)).1) Z k) :
    ∃ h : Fin t → α → ζ → ℝ, (∀ j x z, 0 ≤ h j x z) ∧ (∀ x z, ∑ j, h j x z ≤ 1) ∧
      (1 - ε) * mass P ≤ ∑ j, mass (fun ω => P ω * h j (A ω) (Z ω)) ∧
      ∀ j, WME (fun ω => P ω * h j (A ω) (Z ω))
        (fun ω => cond (gV (A ω) (Z ω)).1 a j)
        (fun ω => (cond (gV (A ω) (Z ω)).2 a' j, Z ω)) k' := by
  classical
  set VV : Ω → X × X := fun ω => gV (A ω) (Z ω) with hVV
  set L : ζ → ℝ := fun z => law P Z z with hL
  have hL0 : ∀ z, 0 ≤ L z := fun z => law_nonneg hP Z z
  set Q : ζ → X × X → ℝ := fun z x => law P (fun ω => (VV ω, Z ω)) (x, z) / L z with hQ
  have hQ0 : ∀ z x, 0 ≤ Q z x := fun z x => div_nonneg (law_nonneg hP _ _) (hL0 z)
  -- Theorem 4.4 in every fibre of positive mass
  have hμ : ∀ z, ∃ μ : Fin t → (Fin t → R) × (Fin t → R) → ℝ,
      (∀ j w, 0 ≤ μ j w) ∧ (∀ j, RowBound j θ (μ j)) ∧
      (∀ w, ∑ j, μ j w ≤ condLaw cond (Q z) a a' w) ∧
      (0 < L z → 1 - ε ≤ ∑ j, ∑ w, μ j w) := by
    intro z
    by_cases hz : 0 < L z
    · have h1 : ∑ x, Q z x = 1 := by
        simp only [hQ]; rw [← sum_div, law_snd]; exact div_self hz.ne'
      have h2 : ∀ x, ∑ x', Q z (x, x') ≤ (2 : ℝ) ^ (-k) := by
        intro x
        simp only [hQ]; rw [← sum_div, sum_law_pair_fst P VV Z x z, div_le_iff₀ hz]
        exact hV x z
      obtain ⟨μ, h0, hR, hS, hT⟩ := hC (Q z) (hQ0 z) h1 h2 a a' ha
      exact ⟨μ, h0, hR, hS, fun _ => hT⟩
    · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun j u u' => by simp, fun w => ?_,
        fun h => absurd h hz⟩
      simp only [sum_const_zero]
      unfold condLaw; exact sum_nonneg fun x _ => by split_ifs <;> simp [hQ0 z x]
  choose μ hμ0 hμR hμS hμT using hμ
  set cl : ζ → (Fin t → R) × (Fin t → R) → ℝ := fun z w => condLaw cond (Q z) a a' w with hcl
  have hcl0 : ∀ z w, 0 ≤ cl z w := fun z w => by
    simp only [hcl]; unfold condLaw; exact sum_nonneg fun x _ => by split_ifs <;> simp [hQ0 z x]
  set cp : X × X → (Fin t → R) × (Fin t → R) := fun x => (cond x.1 a, cond x.2 a') with hcp
  set T : Ω → ((Fin t → R) × (Fin t → R)) × ζ := fun ω => (cp (VV ω), Z ω) with hT
  set H : Fin t → ((Fin t → R) × (Fin t → R)) × ζ → ℝ := fun j c =>
    if cl c.2 c.1 = 0 then 0 else μ c.2 j c.1 / cl c.2 c.1 with hH
  have hH0 : ∀ j c, 0 ≤ H j c := fun j c => by
    simp only [hH]; split_ifs
    · exact le_rfl
    · exact div_nonneg (hμ0 _ _ _) (hcl0 _ _)
  -- the law of `T`
  have hlawT : ∀ c, law P T c = cl c.2 c.1 * L c.2 := by
    rintro ⟨w, z⟩
    by_cases hz : L z = 0
    · have hle : law P T (w, z) ≤ L z := by
        show law P T (w, z) ≤ law P Z z
        rw [← law_snd P (fun ω => cp (VV ω)) Z z]
        exact single_le_sum (f := fun w' => law P (fun ω => (cp (VV ω), Z ω)) (w', z))
          (fun w' _ => law_nonneg hP _ _) (mem_univ w)
      have := law_nonneg hP T (w, z)
      simp only [hz, mul_zero]; linarith
    · simp only [hcl]; unfold condLaw
      have e : (∑ x, if (cond x.1 a, cond x.2 a') = w then Q z x else 0) =
          (∑ x, if cp x = w then law P (fun ω => (VV ω, Z ω)) (x, z) else 0) / L z := by
        rw [sum_div]; refine sum_congr rfl fun x _ => ?_
        simp only [hcp, hQ]; split_ifs <;> simp
      rw [e, sum_law_fn P VV Z cp w z, div_mul_cancel₀ _ hz]
  have hHμ : ∀ j c, H j c * law P T c = μ c.2 j c.1 * L c.2 := by
    intro j c
    rw [hlawT c]; simp only [hH]
    split_ifs with h
    · have hle : μ c.2 j c.1 ≤ cl c.2 c.1 :=
        (single_le_sum (f := fun j' => μ c.2 j' c.1) (fun j' _ => hμ0 _ _ _) (mem_univ j)).trans
          (hμS c.2 c.1)
      have : μ c.2 j c.1 = 0 := le_antisymm (h ▸ hle) (hμ0 _ _ _)
      rw [this]; ring
    · field_simp
  -- sums over `c = (w, z₀)` with the condition `z₀ = z`
  have hsplit : ∀ (p : (Fin t → R) × (Fin t → R) → Prop) [DecidablePred p] (j : Fin t) (z : ζ),
      ∑ c : ((Fin t → R) × (Fin t → R)) × ζ, (if p c.1 ∧ c.2 = z then H j c else 0) * law P T c =
        L z * ∑ w, (if p w then μ z j w else 0) := by
    intro p _ j z
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_eq_single z]
    · by_cases hp : p w
      · simp only [hp, true_and, if_true]; rw [hHμ j (w, z)]; ring
      · simp [hp]
    · intro z0 _ hz0; simp [hz0]
    · simp
  refine ⟨fun j x z => H j (cp (gV x z), z), fun j x z => hH0 j _, fun x z => ?_, ?_, ?_⟩
  · -- the parts sum to at most one
    simp only [hH]
    split_ifs with h
    · simp
    · rw [← sum_div, div_le_one (lt_of_le_of_ne (hcl0 _ _) (Ne.symm h))]
      exact hμS _ _
  · -- the total mass
    have hm : ∀ j, mass (fun ω => P ω * H j (cp (gV (A ω) (Z ω)), Z ω)) =
        ∑ z, L z * ∑ w, μ z j w := by
      intro j
      have e1 : mass (fun ω => P ω * H j (cp (gV (A ω) (Z ω)), Z ω)) =
          ∑ c, H j c * law P T c := by
        rw [sum_law_mul P T (H j)]; unfold mass; exact sum_congr rfl fun ω _ => by ring
      rw [e1, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun w _ => by rw [hHμ j (w, z)]; ring
    simp only [hm]
    rw [sum_comm]
    have hz : ∀ z, L z * (1 - ε) ≤ ∑ j, L z * ∑ w, μ z j w := by
      intro z
      rw [← mul_sum]
      rcases (hL0 z).lt_or_eq with hz | hz
      · exact mul_le_mul_of_nonneg_left (hμT z hz) hz.le
      · rw [← hz]; simp
    calc (1 - ε) * mass P = ∑ z, L z * (1 - ε) := by
          rw [← sum_mul, sum_law]; unfold mass; ring
      _ ≤ _ := sum_le_sum fun z _ => hz z
  · -- the conditional bound of row `j` in part `j`
    intro j
    rintro u ⟨u', z⟩
    have e1 : law (fun ω => P ω * H j (cp (gV (A ω) (Z ω)), Z ω))
        (fun ω => (cond (gV (A ω) (Z ω)).1 a j, (cond (gV (A ω) (Z ω)).2 a' j, Z ω)))
        (u, (u', z)) = L z * ∑ w, (if w.1 j = u ∧ w.2 j = u' then μ z j w else 0) := by
      rw [show (fun ω => (cond (gV (A ω) (Z ω)).1 a j, (cond (gV (A ω) (Z ω)).2 a' j, Z ω))) =
        fun ω => (fun c : ((Fin t → R) × (Fin t → R)) × ζ => (c.1.1 j, (c.1.2 j, c.2))) (T ω)
        from rfl]
      refine (law_mul_fn (γ := R × (R × ζ)) P T (H j)
        (fun c : ((Fin t → R) × (Fin t → R)) × ζ => (c.1.1 j, (c.1.2 j, c.2))) (u, (u', z))).trans ?_
      rw [← hsplit (fun w => w.1 j = u ∧ w.2 j = u') j z]
      refine sum_congr rfl fun c _ => ?_
      congr 1; simp only [Prod.ext_iff, and_assoc]
    have e2 : law (fun ω => P ω * H j (cp (gV (A ω) (Z ω)), Z ω))
        (fun ω => (cond (gV (A ω) (Z ω)).2 a' j, Z ω)) (u', z) =
        L z * ∑ w, (if w.2 j = u' then μ z j w else 0) := by
      rw [show (fun ω => (cond (gV (A ω) (Z ω)).2 a' j, Z ω)) =
        fun ω => (fun c : ((Fin t → R) × (Fin t → R)) × ζ => (c.1.2 j, c.2)) (T ω)
        from rfl]
      refine (law_mul_fn (γ := R × ζ) P T (H j)
        (fun c : ((Fin t → R) × (Fin t → R)) × ζ => (c.1.2 j, c.2)) (u', z)).trans ?_
      rw [← hsplit (fun w => w.2 j = u') j z]
      refine sum_congr rfl fun c _ => ?_
      congr 1; simp only [Prod.ext_iff]
    rw [e1, e2, ← hθ]
    have hRB := hμR z j u u'
    have e3 : ∀ q : (Fin t → R) × (Fin t → R) → Prop, [DecidablePred q] →
        (∑ w, if q w then μ z j w else 0) = ∑ w, (if q w then μ z j w else 0) := fun _ _ => rfl
    calc L z * ∑ w, (if w.1 j = u ∧ w.2 j = u' then μ z j w else 0)
        ≤ L z * (θ * ∑ w, (if w.2 j = u' then μ z j w else 0)) :=
          mul_le_mul_of_nonneg_left hRB (hL0 z)
      _ = _ := by ring

end Prob
