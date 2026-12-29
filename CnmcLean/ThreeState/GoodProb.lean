/-
# The good events have high probability (Lemma D.7)
-/
import CnmcLean.ThreeState.Numerics
import CnmcLean.ThreeState.Decouple
import CnmcLean.ThreeState.Labels

open Finset

set_option maxRecDepth 10000

namespace Cnmc

namespace ThreeState

/-! ### Two facts on random sets -/

section Aux

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Pr[S ⊆ A] = p^{|S|}`. -/
lemma Pr_subset (p : ℝ) (S : Finset α) : Pr p (fun A => S ⊆ A) = p ^ S.card := by
  have h := Finset.prod_add (fun _ : α => p) (fun a => if a ∈ S then 0 else 1 - p) univ
  have h1 : ∏ a : α, (p + if a ∈ S then 0 else 1 - p) = p ^ S.card := by
    have : ∀ a : α, (p + if a ∈ S then 0 else 1 - p) = if a ∈ S then p else 1 := by
      intro a; split_ifs <;> ring
    rw [Finset.prod_congr rfl fun a _ => this a, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const]
  rw [h1, Finset.powerset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.compl_eq_univ_sdiff, Finset.prod_const]
  split_ifs with hA
  · have : ∏ a ∈ Aᶜ, (if a ∈ S then 0 else 1 - p) = (1 - p) ^ (Fintype.card α - A.card) := by
      rw [← Finset.card_compl, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun a ha => ite_eq_right fun haS => ?_
      exact (Finset.mem_compl.1 ha) (hA haS)
    rw [this, wt]
  · obtain ⟨a, haS, haA⟩ := Finset.not_subset.1 hA
    rw [Finset.prod_eq_zero (Finset.mem_compl.2 haA) (by simp [haS]), mul_zero]

/-- `∑_{A ≠ ∅} r^{|A|} ≤ 1/(m-1)` for `n r = 1/m`, `m > 1`, with `n = |α|`. As in the paper, we group the
sets by their size `s`: there are at most `n^s` sets of size `s`, and the geometric series
`∑_{s ≥ 1} m^{-s}` is `1/(m-1)`. -/
lemma sum_nonempty_pow_le {r m : ℝ} (hr : 0 ≤ r) (hm : 1 < m) (h1 : Fintype.card α * r = m⁻¹) :
    ∑ A ∈ (univ : Finset (Finset α)).filter (fun A => A.Nonempty), r ^ A.card ≤
      (m - 1)⁻¹ := by
  have hm0 : 0 < m := by linarith
  set n := Fintype.card α
  -- group by the size
  have h2 : ∑ A ∈ (univ : Finset (Finset α)).filter (fun A => A.Nonempty), r ^ A.card =
      ∑ s ∈ range n, (n.choose (s + 1) : ℝ) * r ^ (s + 1) := by
    have h := Finset.sum_powerset_apply_card (fun s => if s = 0 then (0 : ℝ) else r ^ s)
      (x := (univ : Finset α))
    rw [Finset.powerset_univ, Finset.card_univ, Finset.sum_range_succ'] at h
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, smul_zero,
      add_zero, nsmul_eq_mul] at h
    rw [← h, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hA : A = ∅
    · simp [hA]
    · simp [hA, Finset.nonempty_iff_ne_empty]
  -- at most `n^s` sets of size `s`
  have h3 : ∀ s, (n.choose s : ℝ) * r ^ s ≤ (m⁻¹) ^ s := by
    intro s
    rw [← h1, mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n s) (pow_nonneg hr s)
  -- the geometric series
  have h4 : (1 - m⁻¹) * ∑ s ∈ range n, (m⁻¹) ^ s ≤ 1 := by
    rw [mul_neg_geom_sum]
    have : 0 ≤ (m⁻¹) ^ n := by positivity
    linarith
  rw [h2]
  refine (Finset.sum_le_sum fun s _ => h3 (s + 1)).trans ?_
  have h5 : ∑ s ∈ range n, (m⁻¹) ^ (s + 1) = m⁻¹ * ∑ s ∈ range n, (m⁻¹) ^ s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [h5, inv_eq_one_div (m - 1), le_div_iff₀ (by linarith)]
  calc m⁻¹ * (∑ s ∈ range n, (m⁻¹) ^ s) * (m - 1)
      = (1 - m⁻¹) * ∑ s ∈ range n, (m⁻¹) ^ s := by field_simp
    _ ≤ 1 := h4

end Aux

lemma exp_neg_le_inv {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ u⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hu (by linarith [Real.add_one_le_exp u])

variable {Q M : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]

section Events

variable {x l : ℝ} (hx : 4096 ≤ x) (hl : 6 * l ≤ x ^ 2) (hl1 : 1 ≤ l)
  (hexp : Real.exp l = x ^ 128)
  (hQ : (Fintype.card Q : ℝ) = x ^ 128) (hM : (Fintype.card M : ℝ) = x)

/-- (G1). -/
def EG1 (x : ℝ) (Pres : Finset (Word 3 Q)) : Prop := ∀ X : Fin 3 → Finset Q,
    |((Pres ∩ box X).card : ℝ) - (x ^ 144)⁻¹ * (box X).card| ≤
      (x ^ 4)⁻¹ * ((x ^ 144)⁻¹ * (box X).card) + pLam x

/-- (G1'). -/
def EG1' (x l : ℝ) (Pres : Finset (Word 3 Q)) : Prop :=
  ∀ X : Fin 3 → Finset Q, (∀ i, (X i).Nonempty) →
    ((Pres ∩ box X).card : ℝ) <
      max (Real.exp 2 * ((x ^ 144)⁻¹ * (box X).card)) (2 * (∑ i, ((X i).card : ℝ)) * l)

/-- (G2). -/
def EG2 (x : ℝ) (Pres : Finset (Word 3 Q)) : Prop :=
  ((Pres \ validSet Pres).card : ℝ) ≤ 3 * x ^ 226

open scoped Classical in
/-- (G3). -/
def EG3 (x l : ℝ) (Pres : Finset (Word 3 Q)) : Prop :=
  ∀ (B : Fin 3 → Finset Q) (f : Tamper 3 Q),
    (((shortPts x B f).filter (fun q => q ∈ Pres ∧ f.apply q ∈ Pres)).card : ℝ) ≤
      pY3 x l

/-- (G4). -/
def EG4 (x : ℝ) (Pres : Finset (Word 3 Q)) (lab : Word 3 Q → M) : Prop :=
  ∀ X : Fin 3 → Finset Q, pVh x ≤ (box X).card →
    (codeOf Pres lab).imb (validSet Pres ∩ box X) ≤
      4 / 3 * (x ^ 4)⁻¹ * ((x ^ 144)⁻¹ * (box X).card)

include hx

lemma p_nonneg : 0 ≤ (x ^ 144)⁻¹ := by have : 0 < x := by linarith
                                       positivity

lemma p_le_one : (x ^ 144)⁻¹ ≤ 1 := by
  simpa using inv_pow_le hx 0 144 (c := 1) (by norm_num)

include hQ

/-- The number of boxes is `2^{3m}`. -/
lemma card_boxes : (Fintype.card (Fin 3 → Finset Q) : ℝ) = Real.exp (3 * x ^ 128 * Real.log 2) := by
  have h3 : (2 : ℝ) ^ Fintype.card Q = Real.exp (x ^ 128 * Real.log 2) := by
    rw [← hQ, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h4 : (Fintype.card (Fin 3 → Finset Q) : ℝ) = ((2 : ℝ) ^ Fintype.card Q) ^ 3 := by
    simp [Fintype.card_finset]
  rw [h4, h3, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

lemma prob_G1 : Pr (x ^ 144)⁻¹ (fun A : Finset (Word 3 Q) => ¬ EG1 x A) ≤
    (2 : ℝ) ^ (-(3 * x ^ 128) - 9) := by
  have hx0 : 0 < x := by linarith
  have hd1 : (x ^ 4)⁻¹ ≤ 1 := by simpa using inv_pow_le hx 0 4 (c := 1) (by norm_num)
  -- `δΛ/3 = 2a₁`
  have hL : (x ^ 4)⁻¹ * pLam x / 3 = 2 * pA1 x := by unfold pLam; field_simp; ring
  calc _ ≤ Pr (x ^ 144)⁻¹ (fun A : Finset (Word 3 Q) => ∃ X ∈ (univ : Finset (Fin 3 → Finset Q)),
        (x ^ 4)⁻¹ * ((x ^ 144)⁻¹ * (box X).card) + pLam x <
          |((A ∩ box X).card : ℝ) - (x ^ 144)⁻¹ * (box X).card|) := by
        refine Pr_mono (p_nonneg hx) (p_le_one hx) fun A hA => ?_
        unfold EG1 at hA; push Not at hA
        obtain ⟨X, hX⟩ := hA
        exact ⟨X, mem_univ _, hX⟩
    _ ≤ ∑ X : Fin 3 → Finset Q, 2 * Real.exp (-(2 * pA1 x)) := by
        refine (Pr_exists_le (p_nonneg hx) (p_le_one hx) _ _).trans (Finset.sum_le_sum fun X _ => ?_)
        rw [← hL]
        exact bernstein (p_nonneg hx) (p_le_one hx) (box X) (by positivity) hd1 (pLam_pos hx).le
    _ = 2 * Real.exp (3 * x ^ 128 * Real.log 2 - 2 * pA1 x) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_boxes hx hQ, sub_eq_add_neg,
          Real.exp_add]; ring
    _ ≤ (2 : ℝ) ^ (-(3 * x ^ 128) - 9) := by
        have h1 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
        have h2 : 0 < x ^ 128 := by positivity
        rw [Real.rpow_def_of_pos (by norm_num)]
        nth_rewrite 1 [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
        rw [← Real.exp_add, Real.exp_le_exp]
        unfold pA1
        nlinarith [mul_pos h1 h2]

include hexp

lemma prob_G1' : Pr (x ^ 144)⁻¹ (fun A : Finset (Word 3 Q) => ¬ EG1' x l A) ≤
    ((x ^ 128 - 1) ^ 3)⁻¹ := by
  have hx0 : 0 < x := by linarith
  let NE : Finset (Finset Q) := univ.filter (fun A => A.Nonempty)
  let r : ℝ := Real.exp (-(2 * l))
  have hr : r = (x ^ 256)⁻¹ := by
    simp only [r]
    rw [Real.exp_neg, two_mul, Real.exp_add, hexp, ← pow_add]
  have hr0 : 0 < r := Real.exp_pos _
  have hNr : (Fintype.card Q : ℝ) * r = (x ^ 128)⁻¹ := by
    rw [hQ, hr, show x ^ 256 = x ^ 128 * x ^ 128 by rw [← pow_add]]; field_simp
  have hN1 : 1 < x ^ 128 := one_lt_pow₀ (by linarith) (by norm_num)
  calc _ ≤ Pr (x ^ 144)⁻¹ (fun A : Finset (Word 3 Q) => ∃ X ∈ Fintype.piFinset (fun _ : Fin 3 => NE),
        max (Real.exp 2 * ((x ^ 144)⁻¹ * (box X).card)) (2 * (∑ i, ((X i).card : ℝ)) * l) ≤
          ∑ a ∈ A, if a ∈ box X then (1 : ℝ) else 0) := by
        refine Pr_mono (p_nonneg hx) (p_le_one hx) fun A hA => ?_
        unfold EG1' at hA; push Not at hA
        obtain ⟨X, hX, hlt⟩ := hA
        refine ⟨X, Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨mem_univ _, hX i⟩, ?_⟩
        rw [← card_inter_eq_sum, one_mul]
        exact hlt
    _ ≤ ∑ X ∈ Fintype.piFinset (fun _ : Fin 3 => NE), ∏ i, r ^ (X i).card := by
        refine (Pr_exists_le (p_nonneg hx) (p_le_one hx) _ _).trans (Finset.sum_le_sum fun X _ => ?_)
        refine (chernoff (p_nonneg hx) (p_le_one hx) (fun a => if a ∈ box X then (1 : ℝ) else 0)
          (fun a => by split_ifs <;> norm_num) (fun a => by split_ifs <;> norm_num) ?_).trans ?_
        · have : ∑ a : Word 3 Q, (if a ∈ box X then (1 : ℝ) else 0) = (box X).card := by
            rw [← card_inter_eq_sum, one_mul, Finset.univ_inter]
          rw [this]
          exact le_max_left _ _
        · have : ∏ i, r ^ (X i).card = Real.exp (-(2 * (∑ i, ((X i).card : ℝ)) * l)) := by
            simp only [r, ← Real.exp_nat_mul]
            rw [← Real.exp_sum, ← Finset.sum_mul]
            congr 1; ring
          rw [this, Real.exp_le_exp]
          exact neg_le_neg (le_max_right _ _)
    _ = (∑ A ∈ NE, r ^ A.card) ^ 3 := by
        rw [← Finset.prod_univ_sum (fun _ : Fin 3 => NE) (fun _ A => r ^ A.card),
          Finset.prod_const]
        simp
    _ ≤ ((x ^ 128 - 1)⁻¹) ^ 3 := by
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun A _ => by positivity) ?_ 3
        exact sum_nonempty_pow_le hr0.le hN1 hNr
    _ = _ := by rw [inv_pow]

omit hexp in
lemma prob_G2 : Pr (x ^ 144)⁻¹ (fun A : Finset (Word 3 Q) => ¬ EG2 x A) ≤ (x ^ 2)⁻¹ := by
  have hx0 : 0 < x := by linarith
  let nb : Word 3 Q → Finset (Word 3 Q) := fun q => univ.filter (fun q' => q' ≠ q ∧ AgreeTwo q q')
  have hnb : ∀ q, ((nb q).card : ℝ) ≤ 3 * x ^ 128 := by
    intro q
    have hsub : nb q ⊆ (univ : Finset (Fin 3 × Q)).image (fun y => Function.update q y.1 y.2) := by
      intro q' hq'
      obtain ⟨-, i, j, hij, h1, h2⟩ := (Finset.mem_filter.1 hq').2
      obtain ⟨k, hki, hkj, hk⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ m, m ≠ k → m = i ∨ m = j := by
        have : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ m, m ≠ k → m = i ∨ m = j := by
          decide
        exact this i j hij
      refine Finset.mem_image.2 ⟨(k, q' k), mem_univ _, funext fun m => ?_⟩
      by_cases hm : m = k
      · subst hm; simp
      · dsimp only
        rw [Function.update_of_ne hm]
        rcases hk m hm with rfl | rfl
        · exact h1
        · exact h2
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    rw [← hQ]; exact_mod_cast h1
  have hword : (Fintype.card (Word 3 Q) : ℝ) = x ^ 384 := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rw [hQ, ← pow_mul]
  have hT : 0 < 3 * x ^ 226 := by positivity
  classical
  -- number of deleted points ≤ number of neighbouring pairs in `A`
  have hcount : ∀ A : Finset (Word 3 Q), ((A \ validSet A).card : ℝ) ≤
      ∑ q : Word 3 Q, ∑ q' ∈ nb q, if ({q, q'} : Finset (Word 3 Q)) ⊆ A then (1 : ℝ) else 0 := by
    intro A
    have h1 : ((A \ validSet A).card : ℝ) = ∑ q : Word 3 Q, if q ∈ A \ validSet A then 1 else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
    rw [h1]
    refine Finset.sum_le_sum fun q _ => ?_
    have hnn : ∀ q' ∈ nb q, (0 : ℝ) ≤ if ({q, q'} : Finset (Word 3 Q)) ⊆ A then (1 : ℝ) else 0 :=
      fun q' _ => by split_ifs <;> norm_num
    split_ifs with hq
    · obtain ⟨hqA, hqV⟩ := Finset.mem_sdiff.1 hq
      have : ∃ q' ∈ A, q' ≠ q ∧ AgreeTwo q q' := by
        by_contra hcon
        push Not at hcon
        exact hqV (Finset.mem_filter.2 ⟨hqA, hcon⟩)
      obtain ⟨q', hq'A, hne, hag⟩ := this
      refine le_trans ?_ (Finset.single_le_sum hnn
        (Finset.mem_filter.2 ⟨mem_univ q', hne, hag⟩))
      rw [ite_eq_left]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hqA
      · rwa [Finset.mem_singleton.1 ha]
    · exact Finset.sum_nonneg hnn
  calc _ ≤ ∑ A : Finset (Word 3 Q), wt (x ^ 144)⁻¹ A *
        (((A \ validSet A).card : ℝ) / (3 * x ^ 226)) := by
        refine Pr_le_of_le (p_nonneg hx) (p_le_one hx) _ _ (fun A => by positivity) fun A hA => ?_
        unfold EG2 at hA; push Not at hA
        exact (one_le_div hT).2 hA.le
    _ ≤ ∑ A : Finset (Word 3 Q), wt (x ^ 144)⁻¹ A *
        ((∑ q : Word 3 Q, ∑ q' ∈ nb q, if ({q, q'} : Finset (Word 3 Q)) ⊆ A then (1 : ℝ) else 0) /
          (3 * x ^ 226)) := by
        refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_
          (wt_nonneg (p_nonneg hx) (p_le_one hx) A)
        exact div_le_div_of_nonneg_right (hcount A) hT.le
    _ = (∑ q : Word 3 Q, ∑ q' ∈ nb q, Pr (x ^ 144)⁻¹ (fun A => ({q, q'} : Finset (Word 3 Q)) ⊆ A)) /
          (3 * x ^ 226) := by
        simp only [← mul_div_assoc]
        rw [← Finset.sum_div]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q' _ => ?_
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs <;> simp
    _ ≤ (∑ _q : Word 3 Q, (3 * x ^ 128) * ((x ^ 144)⁻¹) ^ 2) / (3 * x ^ 226) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => ?_) hT.le
        calc _ = ∑ _q' ∈ nb q, ((x ^ 144)⁻¹) ^ 2 := by
              refine Finset.sum_congr rfl fun q' hq' => ?_
              rw [Pr_subset, Finset.card_pair (Finset.mem_filter.1 hq').2.1.symm]
          _ = ((nb q).card : ℝ) * ((x ^ 144)⁻¹) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hnb q) (by positivity)
    _ = (x ^ 2)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hword]
        field_simp

include hl1

omit hexp in
/-- On (G1) and (G1'), the hypotheses of the decoupling lemma hold for `U₀(B,f)`. -/
lemma decouple_hyps {A : Finset (Word 3 Q)} (h1 : EG1 x A) (h1' : EG1' x l A)
    (B : Fin 3 → Finset Q) (f : Tamper 3 Q) (Q₀ : Finset (Word 3 Q))
    (hQ₀ : ∀ q ∈ Q₀, q ∈ box B ∧ ∀ i, ((preSide B f i (f.apply q i)).card : ℝ) ≤ x ^ 64) :
    ((A ∩ Q₀).card : ℝ) ≤ pR1 x ∧
      ∀ w, (((A ∩ Q₀).filter (fun q => f.apply q = w)).card : ℝ) ≤ 6 * x ^ 64 * l := by
  have hx0 : 0 < x := by linarith
  constructor
  · have h2 := (abs_le.1 (h1 (fun _ => univ))).2
    have h3 : (x ^ 144)⁻¹ * ((box (fun _ : Fin 3 => (univ : Finset Q))).card : ℝ) = x ^ 240 := by
      rw [card_box3, Finset.card_univ, hQ]; field_simp
    rw [h3] at h2
    have h4 : ((A ∩ Q₀).card : ℝ) ≤ ((A ∩ box (fun _ : Fin 3 => (univ : Finset Q))).card : ℝ) := by
      refine Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_inter_left fun c _ => ?_))
      simp [Fintype.mem_piFinset]
    unfold pR1; linarith
  · intro w
    rcases ((A ∩ Q₀).filter (fun q => f.apply q = w)).eq_empty_or_nonempty with he | ⟨q₀, hq₀⟩
    · rw [he]; simp; positivity
    obtain ⟨hq₀', rfl⟩ := Finset.mem_filter.1 hq₀
    obtain ⟨hB₀, hsm⟩ := hQ₀ q₀ (Finset.mem_inter.1 hq₀').2
    have hG := h1' (fun i => preSide B f i (f.apply q₀ i)) fun i =>
      ⟨q₀ i, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 hB₀ i, rfl⟩⟩
    have hsub : (((A ∩ Q₀).filter (fun q => f.apply q = f.apply q₀)).card : ℝ) ≤
        ((A ∩ box (fun i => preSide B f i (f.apply q₀ i))).card : ℝ) := by
      refine Nat.cast_le.2 (Finset.card_le_card fun q hq => ?_)
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
      obtain ⟨hqA, hqQ⟩ := Finset.mem_inter.1 hq1
      refine Finset.mem_inter.2 ⟨hqA, Fintype.mem_piFinset.2 fun i => ?_⟩
      exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 (hQ₀ q hqQ).1 i, congrFun hq2 i⟩
    refine hsub.trans (hG.le.trans (max_le ?_ ?_))
    · rw [card_box3]
      have h2 : ((preSide B f 0 (f.apply q₀ 0)).card : ℝ) * (preSide B f 1 (f.apply q₀ 1)).card *
          (preSide B f 2 (f.apply q₀ 2)).card ≤ x ^ 64 * x ^ 64 * x ^ 64 := by
        gcongr <;> exact hsm _
      calc _ ≤ 8 * ((x ^ 144)⁻¹ * (x ^ 64 * x ^ 64 * x ^ 64)) := by
            gcongr
            exact exp_two_le
        _ = 8 * x ^ 48 := by field_simp
        _ ≤ x ^ (48 + 16) := mul_pow_le hx 48 16 (by norm_num)
        _ ≤ 6 * x ^ 64 * l := by
            have : 0 < x ^ 64 := by positivity
            norm_num; nlinarith
    · rw [Fin.sum_univ_three]
      have := hsm 0; have := hsm 1; have := hsm 2
      have h3 : ((preSide B f 0 (f.apply q₀ 0)).card : ℝ) + (preSide B f 1 (f.apply q₀ 1)).card +
          (preSide B f 2 (f.apply q₀ 2)).card ≤ 3 * x ^ 64 := by linarith
      nlinarith

include hexp

/-- The number of queries. -/
lemma card_queries : (Fintype.card (Tamper 3 Q) : ℝ) = Real.exp (3 * (x ^ 128 * l)) := by
  have h1 : (Fintype.card (Tamper 3 Q) : ℝ) = ((Fintype.card Q : ℝ) ^ Fintype.card Q) ^ 3 := by
    simp
  have h2 : (Fintype.card Q : ℝ) = Real.exp l := by rw [hQ, hexp]
  have h3 : (Fintype.card Q : ℝ) ^ Fintype.card Q = Real.exp (x ^ 128 * l) := by
    rw [← hQ, Real.exp_nat_mul, ← h2]
  rw [h1, h3, ← Real.exp_nat_mul]
  norm_num

lemma prob_G3 : Pr (x ^ 144)⁻¹ (fun A : Finset (Word 3 Q) => EG1 x A ∧ EG1' x l A ∧ ¬ EG3 x l A) ≤
    6 * (x ^ 128)⁻¹ := by
  classical
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < l := by linarith
  have h128 : 0 < x ^ 128 := by positivity
  let h : ℝ := 6 * x ^ 64 * l
  have hh : 0 < h := by positivity
  let s : ℝ := max (Real.exp 2 * ((x ^ 144)⁻¹ * pR1 x) / h) (pA2 x l)
  have hhs : h * s = max (Real.exp 2 * ((x ^ 144)⁻¹ * pR1 x)) (h * pA2 x l) := by
    simp only [s]
    rw [mul_max_of_nonneg _ _ hh.le, mul_div_cancel₀ _ hh.ne']
  let Ev : (Fin 3 → Finset Q) × Tamper 3 Q → Finset (Word 3 Q) → Prop := fun y A =>
    6 * (h * s) < (((shortPts x y.1 y.2).filter (fun q => q ∈ A ∧ y.2.apply q ∈ A)).card : ℝ) ∧
      ((A ∩ shortPts x y.1 y.2).card : ℝ) ≤ pR1 x ∧
      ∀ w, (((A ∩ shortPts x y.1 y.2).filter (fun q => y.2.apply q = w)).card : ℝ) ≤ h
  have hEv : ∀ y, Pr (x ^ 144)⁻¹ (Ev y) ≤ 6 * Real.exp (-pA2 x l) := by
    rintro ⟨B, f⟩
    refine (decouple (p_nonneg hx) (p_le_one hx) (shortPts x B f) f.apply
      (fun q hq => (Finset.mem_filter.1 hq).2.1) hh ?_).trans ?_
    · rw [hhs]; exact le_max_left _ _
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _)))
        (by norm_num)
  calc _ ≤ Pr (x ^ 144)⁻¹ (fun A : Finset (Word 3 Q) =>
        ∃ y ∈ (univ : Finset ((Fin 3 → Finset Q) × Tamper 3 Q)), Ev y A) := by
        refine Pr_mono (p_nonneg hx) (p_le_one hx) fun A hA => ?_
        obtain ⟨h1, h1', h3⟩ := hA
        unfold EG3 at h3; push Not at h3
        obtain ⟨B, f, hlt⟩ := h3
        refine ⟨(B, f), mem_univ _, ?_, decouple_hyps hx hl1 hQ h1 h1' B f _ fun q hq => ?_⟩
        · rw [hhs]; exact hlt
        · obtain ⟨h4, -, h5⟩ := Finset.mem_filter.1 hq
          exact ⟨h4, h5⟩
    _ ≤ ∑ _y : (Fin 3 → Finset Q) × Tamper 3 Q, 6 * Real.exp (-pA2 x l) :=
        (Pr_exists_le (p_nonneg hx) (p_le_one hx) _ _).trans (Finset.sum_le_sum fun y _ => hEv y)
    _ = (Fintype.card (Fin 3 → Finset Q) : ℝ) * Fintype.card (Tamper 3 Q) *
          (6 * Real.exp (-pA2 x l)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]; push_cast; ring
    _ = 6 * Real.exp (3 * x ^ 128 * Real.log 2 + 3 * (x ^ 128 * l) - pA2 x l) := by
        rw [card_queries hx hl1 hexp hQ, card_boxes hx hQ, sub_eq_add_neg, Real.exp_add,
          Real.exp_add]; ring
    _ = 6 * (x ^ 128)⁻¹ := by
        have h1 : (x ^ 128)⁻¹ = Real.exp (-l) := by rw [Real.exp_neg, hexp]
        rw [h1]; congr 2; unfold pA2; ring

include hl hM

open scoped Classical in
/-- (G4): for every value of `Pres` for which (G1) holds, the fraction of the labellings violating
(G4) is at most `1/m`, by (N7). -/
lemma prob_G4 [Nonempty M] (Pres : Finset (Word 3 Q)) (h1 : EG1 x Pres) :
    (∑ lab : Word 3 Q → M, if EG4 x Pres lab then (0 : ℝ) else 1) ≤
      (x ^ 128)⁻¹ * (Fintype.card M : ℝ) ^ Fintype.card (Word 3 Q) := by
  have hx0 : 0 < x := by linarith
  set W : ℝ := (Fintype.card M : ℝ) ^ Fintype.card (Word 3 Q)
  have hW : 0 ≤ W := by positivity
  have hK : (0 : ℝ) < Fintype.card M := by rw [hM]; exact hx0
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (x ^ 4)⁻¹ := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hd1 : 100 * d ≤ 1 := by
    rw [hd]; simpa using inv_pow_le hx 0 4 (c := 100) (by norm_num)
  have ha0 : 0 ≤ pA1 x := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    unfold pA1; positivity
  -- `Y X = Γ ∩ X`, `μ X = p|X|`, and the index set of the union bound
  let Y : (Fin 3 → Finset Q) → Finset (Word 3 Q) := fun X => validSet Pres ∩ box X
  let μ : (Fin 3 → Finset Q) → ℝ := fun X => (x ^ 144)⁻¹ * (box X).card
  let bad : (Fin 3 → Finset Q) × Finset M → (Word 3 Q → M) → ℝ := fun y lab =>
    if (pVh x ≤ (box y.1).card ∧ 2 * y.2.card ≤ Fintype.card M) ∧ 4 / 3 * d * μ y.1 <
      |(((Y y.1).filter (fun q => lab q ∈ y.2)).card : ℝ) -
        (y.2.card : ℝ) / Fintype.card M * (Y y.1).card|
    then 1 else 0
  have hbad0 : ∀ y lab, 0 ≤ bad y lab := fun y lab => by
    simp only [bad]; split_ifs <;> norm_num
  -- one heavy box and one set `S` of messages
  have hbad : ∀ y, ∑ lab, bad y lab ≤
      2 * Real.exp (-(16 / 9 * (1 - 2 * d) * pA1 x)) * W := by
    rintro ⟨X, S⟩
    by_cases hs : pVh x ≤ (box X).card ∧ 2 * S.card ≤ Fintype.card M
    · obtain ⟨hX, hS⟩ := hs
      -- `p|X| ≥ ν^*`, and thus `N = |Γ ∩ X| ≤ (1+2δ)p|X|`
      have hν : pNu x ≤ μ X := by
        have h2 : (x ^ 144)⁻¹ * pVh x = pNu x := by unfold pVh; field_simp
        rw [← h2]; exact mul_le_mul_of_nonneg_left hX (by positivity)
      have hν6 : 6 * pA1 x ≤ d ^ 2 * μ X := by
        have h2 : d ^ 2 * pNu x = 6 * pA1 x := by rw [hd]; unfold pNu pLam; field_simp
        rw [← h2]; exact mul_le_mul_of_nonneg_left hν (by positivity)
      have hμ0 : 0 ≤ μ X := by simp only [μ]; positivity
      have hN : ((Y X).card : ℝ) ≤ (1 + 2 * d) * μ X := by
        have h2 : ((Y X).card : ℝ) ≤ (Pres ∩ box X).card := by
          exact_mod_cast Finset.card_le_card
            (Finset.inter_subset_inter_right (validSet_subset _))
        have h3 := (abs_le.1 (h1 X)).2
        have h4 : pLam x ≤ d * μ X := by
          have h5 : d * pNu x = pLam x := by rw [hd]; unfold pNu; field_simp
          rw [← h5]; exact mul_le_mul_of_nonneg_left hν hd0.le
        rw [← hd] at h3
        change _ ≤ d * μ X + pLam x at h3
        change _ - μ X ≤ _ at h3
        linarith
      -- the mean `ν` is at most `N/2 ≤ (1/2+δ)p|X|`
      have hmean : (S.card : ℝ) / Fintype.card M * (Y X).card ≤ (1 / 2 + d) * μ X := by
        have h2 : (S.card : ℝ) / Fintype.card M ≤ 1 / 2 := by
          rw [div_le_iff₀ hK]
          have : 2 * (S.card : ℝ) ≤ Fintype.card M := by exact_mod_cast hS
          linarith
        calc _ ≤ 1 / 2 * ((1 + 2 * d) * μ X) :=
              mul_le_mul h2 hN (Nat.cast_nonneg _) (by norm_num)
          _ = _ := by ring
      have hL : 0 ≤ (1 / 2 - d) * (4 / 3 * d) * μ X :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) hμ0
      have ht := lab_tail (Y X) S (d := 4 / 3 * d) (L := (1 / 2 - d) * (4 / 3 * d) * μ X)
        (by positivity) (by linarith) hL
      refine le_trans (Finset.sum_le_sum fun lab _ => ?_) (ht.trans ?_)
      · simp only [bad, hX, hS, true_and]
        have h2 := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 4 / 3 * d by positivity)
        split_ifs with c1 c2
        · exact le_rfl
        · exact absurd (lt_of_le_of_lt (by linarith) c1) c2
        · norm_num
        · exact le_rfl
      · have h2 : 16 / 9 * (1 - 2 * d) * pA1 x ≤
            4 / 3 * d * ((1 / 2 - d) * (4 / 3 * d) * μ X) / 3 := by
          have h3 := mul_le_mul_of_nonneg_left hν6
            (show 0 ≤ 8 / 27 * (1 - 2 * d) from mul_nonneg (by norm_num) (by linarith))
          calc _ = 8 / 27 * (1 - 2 * d) * (6 * pA1 x) := by ring
            _ ≤ _ := h3
            _ = _ := by ring
        gcongr
    · have : ∑ lab, bad (X, S) lab = 0 := Finset.sum_eq_zero fun lab _ => by
        simp only [bad, hs, false_and, ite_false]
      rw [this]; positivity
  -- the number of indices is `2^{3m+|ℳ|}`
  have hcard : (Fintype.card ((Fin 3 → Finset Q) × Finset M) : ℝ) =
      Real.exp ((3 * x ^ 128 + x) * Real.log 2) := by
    have h2 : (Fintype.card (Finset M) : ℝ) = Real.exp (x * Real.log 2) := by
      rw [← hM, Real.exp_nat_mul, Real.exp_log (by norm_num), Fintype.card_finset]
      push_cast; rfl
    rw [Fintype.card_prod, Nat.cast_mul, h2, card_boxes hx hQ, ← Real.exp_add]
    congr 1; ring
  calc _ ≤ ∑ lab : Word 3 Q → M, ∑ y, bad y lab := by
        refine Finset.sum_le_sum fun lab _ => ?_
        split_ifs with hall
        · exact Finset.sum_nonneg fun y _ => hbad0 y lab
        · unfold EG4 at hall
          push Not at hall
          obtain ⟨X, hX, hm⟩ := hall
          obtain ⟨S, hS, hSm⟩ : ∃ S : Finset M, 2 * S.card ≤ Fintype.card M ∧ 4 / 3 * d * μ X <
              |(((Y X).filter (fun q => lab q ∈ S)).card : ℝ) -
                (S.card : ℝ) / Fintype.card M * (Y X).card| := by
            by_contra hcon
            push Not at hcon
            have h2 := imb_le_of_sets (Y X) lab hcon
            refine absurd hm (not_lt.2 ?_)
            unfold Decoder.imb
            simp only [labCount_eq (Finset.inter_subset_left : Y X ⊆ validSet Pres)]
            rw [← hd]; exact h2
          refine le_trans ?_ (Finset.single_le_sum (fun y _ => hbad0 y lab)
            (mem_univ ((X, S) : (Fin 3 → Finset Q) × Finset M)))
          simp only [bad]
          rw [ite_eq_left ⟨⟨hX, hS⟩, hSm⟩]
    _ = ∑ y, ∑ lab : Word 3 Q → M, bad y lab := Finset.sum_comm
    _ ≤ ∑ _y : (Fin 3 → Finset Q) × Finset M,
          2 * Real.exp (-(16 / 9 * (1 - 2 * d) * pA1 x)) * W :=
        Finset.sum_le_sum fun y _ => hbad y
    _ = Real.exp ((3 * x ^ 128 + x + 1) * Real.log 2 + l - 16 / 9 * (1 - 2 * d) * pA1 x) *
          Real.exp (-l) * W := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        nth_rewrite 2 [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
        rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ ≤ 1 * Real.exp (-l) * W := by
        gcongr
        exact Real.exp_le_one_iff.2 (by rw [hd]; linarith [num7 hx hl])
    _ = _ := by rw [one_mul, Real.exp_neg, hexp]

end Events

/-! ### The probability space of Construction 5.1 -/

section Prob

variable [Nonempty M] {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)

omit [Fintype M] [DecidableEq M] [Nonempty M] in
lemma presWeight_eq (p : ℝ) (A : Finset (Word 3 Q)) : presWeight p A = wt p A := rfl

omit [DecidableEq M] in
lemma prob_not (p : ℝ) (P : Finset (Word 3 Q) → (Word 3 Q → M) → Prop) :
    prob p P + prob p (fun A lab => ¬ P A lab) =
      prob (Q := Q) (M := M) p (fun _ _ => True) := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun lab _ => ?_
  by_cases h : P A lab <;> simp [h]

include hp hp1

lemma prob_mono {P P' : Finset (Word 3 Q) → (Word 3 Q → M) → Prop}
    (h : ∀ A lab, P A lab → P' A lab) : prob p P ≤ prob p P' := by
  refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun lab _ => ?_
  have : 0 ≤ presWeight p A / (Fintype.card M : ℝ) ^ Fintype.card (Word 3 Q) :=
    div_nonneg (wt_nonneg hp hp1 A) (by positivity)
  by_cases h1 : P A lab
  · simp [h1, h A lab h1]
  · simp only [h1, ite_false]; split_ifs <;> first | exact this | exact le_rfl

open scoped Classical in
/-- If an event is contained in `E(Pres) ∨ E'(Pres, lab)` and, for every `Pres`, `E'` holds for
at most a fraction `c` of the labellings, its probability is at most `Pr[E] + c`. -/
lemma prob_le_add (P : Finset (Word 3 Q) → (Word 3 Q → M) → Prop) (E : Finset (Word 3 Q) → Prop)
    (E' : Finset (Word 3 Q) → (Word 3 Q → M) → Prop) (c : ℝ)
    (h : ∀ A lab, P A lab → E A ∨ E' A lab)
    (hE' : ∀ A, (∑ lab : Word 3 Q → M, if E' A lab then (1 : ℝ) else 0) ≤
      c * (Fintype.card M : ℝ) ^ Fintype.card (Word 3 Q)) :
    prob p P ≤ Pr p E + c := by
  have hW : 0 < (Fintype.card M : ℝ) ^ Fintype.card (Word 3 Q) := by
    have : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
    positivity
  have hcardlab : (Fintype.card (Word 3 Q → M) : ℝ) =
      (Fintype.card M : ℝ) ^ Fintype.card (Word 3 Q) := by
    rw [Fintype.card_fun]; push_cast; rfl
  set W : ℝ := (Fintype.card M : ℝ) ^ Fintype.card (Word 3 Q)
  have h1 : ∀ A : Finset (Word 3 Q), (∑ lab : Word 3 Q → M,
      if P A lab then presWeight p A / W else 0) ≤ (if E A then wt p A else 0) + wt p A * c := by
    intro A
    have hw := wt_nonneg hp hp1 A
    calc _ ≤ ∑ lab : Word 3 Q → M, ((if E A then wt p A / W else 0) +
          wt p A / W * (if E' A lab then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun lab _ => ?_
          have hwW : 0 ≤ wt p A / W := div_nonneg hw hW.le
          rw [presWeight_eq]
          by_cases hP : P A lab
          · rcases h A lab hP with hE | hE <;> simp only [hP, hE, ite_true, mul_one]
            · split_ifs <;> simp [hwW]
            · split_ifs <;> simp [hwW]
          · simp only [hP, ite_false]
            split_ifs <;> simp [hwW]
      _ = (if E A then wt p A else 0) +
            wt p A / W * ∑ lab : Word 3 Q → M, (if E' A lab then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, hcardlab]
          congr 1
          split_ifs
          · field_simp
          · simp
      _ ≤ _ := by
          have h2 := mul_le_mul_of_nonneg_left (hE' A) (div_nonneg hw hW.le)
          have h3 : wt p A / W * (c * W) = wt p A * c := by field_simp
          linarith
  calc prob p P ≤ ∑ A : Finset (Word 3 Q), ((if E A then wt p A else 0) + wt p A * c) :=
        Finset.sum_le_sum fun A _ => h1 A
    _ = Pr p E + c := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_wt, one_mul]; rfl

end Prob

/-- Lemma D.7 (good events): the failure probability is at most `2 x^{-2} = 2 N^{-1/64}`. -/
theorem prob_not_good {x l : ℝ} (hx : 4096 ≤ x) (hl : 6 * l ≤ x ^ 2) (hl1 : 1 ≤ l)
    (hexp : Real.exp l = x ^ 128) (hQ : (Fintype.card Q : ℝ) = x ^ 128)
    (hM : (Fintype.card M : ℝ) = x) :
    prob (Q := Q) (M := M) (x ^ 144)⁻¹ (fun Pres lab => ¬ Good x l Pres lab) ≤
      2 * (x ^ 2)⁻¹ := by
  classical
  have hx0 : 0 < x := by linarith
  haveI : Nonempty M := by
    rw [← Fintype.card_pos_iff]
    have : (0 : ℝ) < Fintype.card M := by rw [hM]; exact hx0
    exact_mod_cast this
  have hp := p_nonneg hx
  have hp1 := p_le_one hx
  let E : Finset (Word 3 Q) → Prop := fun A =>
    ¬ EG1 x A ∨ ¬ EG1' x l A ∨ ¬ EG2 x A ∨ (EG1 x A ∧ EG1' x l A ∧ ¬ EG3 x l A)
  have h1 := prob_le_add (M := M) hp hp1 (fun Pres lab => ¬ Good x l Pres lab) E
    (fun A lab => EG1 x A ∧ ¬ EG4 x A lab) (x ^ 128)⁻¹ (fun A lab hA => by
      by_contra hcon
      push Not at hcon
      obtain ⟨hE, h4⟩ := hcon
      simp only [E] at hE
      push Not at hE
      obtain ⟨a1, a2, a3, a4⟩ := hE
      exact hA ⟨a1, a2, a3, a4 a1 a2, h4 a1⟩)
    (fun A => by
      by_cases hA : EG1 x A
      · refine le_trans (le_of_eq ?_) (prob_G4 hx hl hl1 hexp hQ hM A hA)
        refine Finset.sum_congr rfl fun lab _ => ?_
        by_cases h : EG4 x A lab <;> simp [hA, h]
      · simp only [hA, false_and, ite_false, Finset.sum_const_zero]
        positivity)
  have h2 : Pr (x ^ 144)⁻¹ E ≤ (2 : ℝ) ^ (-(3 * x ^ 128) - 9) + (((x ^ 128 - 1) ^ 3)⁻¹ + ((x ^ 2)⁻¹ +
      6 * (x ^ 128)⁻¹)) := by
    refine (Pr_or_le hp hp1 _ _).trans (add_le_add (prob_G1 hx hQ) ?_)
    refine (Pr_or_le hp hp1 _ _).trans (add_le_add (prob_G1' hx hexp hQ) ?_)
    exact (Pr_or_le hp hp1 _ _).trans (add_le_add (prob_G2 hx hQ) (prob_G3 hx hl1 hexp hQ))
  -- the terms of (G1), (G1'), (G3) and (G4) add up to at most `m^{-1/64}`
  have hm1 : 2 ≤ x ^ 128 := by
    have := mul_pow_le hx 0 128 (c := 2) (by norm_num)
    norm_num at this; exact this
  have b1 : (2 : ℝ) ^ (-(3 * x ^ 128) - 9) ≤ (x ^ 128)⁻¹ := by
    have h5 : 0.6 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    refine le_trans ?_ (exp_neg_le_inv (by linarith))
    rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
    nlinarith
  have b2 : ((x ^ 128 - 1) ^ 3)⁻¹ ≤ 2 * (x ^ 128)⁻¹ := by
    have h5 : x ^ 128 / 2 ≤ (x ^ 128 - 1) ^ 3 := by
      have h6 : x ^ 128 - 1 ≤ (x ^ 128 - 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    calc _ ≤ (x ^ 128 / 2)⁻¹ := inv_anti₀ (by linarith) h5
      _ = _ := by rw [inv_div]; ring
  have h3 : 10 * (x ^ (2 + 126))⁻¹ ≤ (x ^ 2)⁻¹ := inv_pow_le hx 2 126 (by norm_num)
  norm_num at h3
  linarith

end ThreeState

end Cnmc
