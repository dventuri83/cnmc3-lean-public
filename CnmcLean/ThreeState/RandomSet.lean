/-
# Tail bounds for a `p`-random subset of a finite set (App. D.1)

`Pr p P` is the probability of `P A` when `A ⊆ α` contains each point independently with
probability `p`. It is an explicit finite sum, so that no measure theory is needed.
-/
import Mathlib

open Finset

namespace Cnmc

namespace ThreeState

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Probability of the set `A` when each point is kept independently with probability `p`. -/
noncomputable def wt (p : ℝ) (A : Finset α) : ℝ :=
  p ^ A.card * (1 - p) ^ (Fintype.card α - A.card)

lemma wt_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset α) : 0 ≤ wt p A :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _)

/-- Independence: `E ∏_{a ∈ A} g a = ∏_a (p g(a) + 1 - p)`. -/
lemma sum_wt_mul_prod (p : ℝ) (g : α → ℝ) :
    ∑ A : Finset α, wt p A * ∏ a ∈ A, g a = ∏ a, (p * g a + (1 - p)) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, ← Finset.compl_eq_univ_sdiff,
    Finset.card_compl, wt]
  ring

lemma sum_wt (p : ℝ) : ∑ A : Finset α, wt p A = 1 := by
  have := sum_wt_mul_prod (α := α) p (fun _ => 1)
  simpa using this

lemma wt_eq_prod (p : ℝ) (A : Finset α) : wt p A = ∏ a, if a ∈ A then p else 1 - p := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, wt]
  congr 2
  · simp
  · rw [← Finset.card_compl]
    congr 1
    ext; simp

open scoped Classical in
/-- `Pr_A[P A]` for a `p`-random set `A`. -/
noncomputable def Pr (p : ℝ) (P : Finset α → Prop) : ℝ :=
  ∑ A : Finset α, if P A then wt p A else 0

section Basic

variable {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
include hp hp1

lemma Pr_nonneg (P : Finset α → Prop) : 0 ≤ Pr p P :=
  Finset.sum_nonneg fun A _ => by split_ifs <;> first | exact wt_nonneg hp hp1 A | exact le_rfl

/-- Markov's inequality in the form used. -/
lemma Pr_le_of_le (P : Finset α → Prop) (F : Finset α → ℝ) (hF : ∀ A, 0 ≤ F A)
    (h : ∀ A, P A → 1 ≤ F A) : Pr p P ≤ ∑ A, wt p A * F A := by
  refine Finset.sum_le_sum fun A _ => ?_
  have := wt_nonneg hp hp1 A
  split_ifs with hA
  · nlinarith [h A hA]
  · exact mul_nonneg this (hF A)

lemma Pr_mono {P P' : Finset α → Prop} (h : ∀ A, P A → P' A) : Pr p P ≤ Pr p P' := by
  refine Finset.sum_le_sum fun A _ => ?_
  have := wt_nonneg hp hp1 A
  by_cases h1 : P A
  · simp [h1, h A h1]
  · simp only [h1, ite_false]; split_ifs <;> first | exact this | exact le_rfl

lemma Pr_exists_le {ι : Type*} (I : Finset ι) (P : ι → Finset α → Prop) :
    Pr p (fun A => ∃ i ∈ I, P i A) ≤ ∑ i ∈ I, Pr p (P i) := by
  classical
  unfold Pr
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun A _ => ?_
  have hw := wt_nonneg hp hp1 A
  have hn : ∀ i ∈ I, 0 ≤ (if P i A then wt p A else 0) := fun i _ => by split_ifs <;> simp [hw]
  split_ifs with h
  · obtain ⟨i, hi, hPi⟩ := h
    refine le_trans ?_ (Finset.single_le_sum hn hi)
    simp [hPi]
  · exact Finset.sum_nonneg hn

lemma Pr_or_le (P P' : Finset α → Prop) : Pr p (fun A => P A ∨ P' A) ≤ Pr p P + Pr p P' := by
  unfold Pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun A _ => ?_
  have hw := wt_nonneg hp hp1 A
  by_cases h1 : P A <;> by_cases h2 : P' A <;> simp [h1, h2, hw]

/-- Conditioning on `A ∩ K`: if for every fixed value of `A ∩ K` the event has probability
at most `c` over `A ∖ K`, then it has probability at most `c`. -/
lemma Pr_le_of_cond (K : Finset α) (P : Finset α → Prop) (c : ℝ)
    (h : ∀ A₁ : Finset α, Pr p (fun A => P ((A₁ ∩ K) ∪ (A \ K))) ≤ c) : Pr p P ≤ c := by
  classical
  -- the involution exchanging `A₁ ∖ K` and `A₂ ∖ K`
  let mix : Finset α → Finset α → Finset α := fun A₁ A₂ => (A₁ ∩ K) ∪ (A₂ \ K)
  have hmem : ∀ A₁ A₂ a, a ∈ mix A₁ A₂ ↔ if a ∈ K then a ∈ A₁ else a ∈ A₂ := by
    intro A₁ A₂ a
    simp only [mix, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    split_ifs with hK <;> simp [hK]
  have hmix : ∀ A₁ A₂, mix (mix A₁ A₂) (mix A₂ A₁) = A₁ := by
    intro A₁ A₂; ext a; rw [hmem]
    by_cases hK : a ∈ K <;> simp [hK, hmem]
  let e : Finset α × Finset α ≃ Finset α × Finset α :=
    { toFun := fun x => (mix x.1 x.2, mix x.2 x.1)
      invFun := fun x => (mix x.1 x.2, mix x.2 x.1)
      left_inv := fun x => by simp [hmix]
      right_inv := fun x => by simp [hmix] }
  have hwt : ∀ A₁ A₂ : Finset α, wt p (mix A₁ A₂) * wt p (mix A₂ A₁) = wt p A₁ * wt p A₂ := by
    intro A₁ A₂
    simp only [wt_eq_prod, ← Finset.prod_mul_distrib, hmem]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases hK : a ∈ K <;> simp [hK, mul_comm]
  have h1 : Pr p P = ∑ x : Finset α × Finset α,
      wt p x.1 * wt p x.2 * (if P x.1 then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ => ?_
    have : ∀ A₂ : Finset α, wt p A * wt p A₂ * (if P A then (1 : ℝ) else 0) =
        (wt p A * (if P A then 1 else 0)) * wt p A₂ := fun _ => by ring
    simp only [this]
    rw [← Finset.mul_sum, sum_wt]
    split_ifs <;> simp
  rw [h1, ← e.sum_comp]
  have h2 : ∀ x : Finset α × Finset α,
      wt p (e x).1 * wt p (e x).2 * (if P (e x).1 then (1 : ℝ) else 0) =
        wt p x.1 * (if P (mix x.1 x.2) then wt p x.2 else 0) := by
    intro x
    change wt p (mix x.1 x.2) * wt p (mix x.2 x.1) * (if P (mix x.1 x.2) then (1 : ℝ) else 0) = _
    rw [hwt]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => h2 x, Fintype.sum_prod_type]
  calc ∑ A₁ : Finset α, ∑ A₂ : Finset α, wt p A₁ * (if P (mix A₁ A₂) then wt p A₂ else 0)
      = ∑ A₁ : Finset α, wt p A₁ * Pr p (fun A => P (mix A₁ A)) := by
        refine Finset.sum_congr rfl fun A₁ _ => ?_
        rw [← Finset.mul_sum]; rfl
    _ ≤ ∑ A₁ : Finset α, wt p A₁ * c :=
        Finset.sum_le_sum fun A₁ _ => mul_le_mul_of_nonneg_left (h A₁) (wt_nonneg hp hp1 A₁)
    _ = c := by rw [← Finset.sum_mul, sum_wt, one_mul]

/-- `E exp(∑_{a ∈ A} c a) ≤ exp(p ∑_a (e^{c a} - 1))`. -/
lemma mgf_le (c : α → ℝ) :
    ∑ A : Finset α, wt p A * Real.exp (∑ a ∈ A, c a) ≤
      Real.exp (p * ∑ a, (Real.exp (c a) - 1)) := by
  simp only [Real.exp_sum]
  rw [sum_wt_mul_prod, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun a _ => ?_) fun a _ => ?_
  · have := Real.exp_pos (c a); nlinarith [mul_nonneg hp this.le]
  · have := Real.add_one_le_exp (p * (Real.exp (c a) - 1)); linarith

omit hp hp1 in
lemma card_inter_eq_sum (A X : Finset α) (l : ℝ) :
    l * ((A ∩ X).card : ℝ) = ∑ a ∈ A, if a ∈ X then l else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, mul_comm]

omit hp hp1 in
lemma sum_exp_ite (X : Finset α) (l : ℝ) :
    ∑ a, (Real.exp (if a ∈ X then l else 0) - 1) = X.card * (Real.exp l - 1) := by
  have : ∀ a, Real.exp (if a ∈ X then l else 0) - 1 = if a ∈ X then Real.exp l - 1 else 0 := by
    intro a; split_ifs <;> simp
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- Lemma D.2 (Bernstein, in the form used). As in the paper, the proof gives the exponent `δ'Λ'/2`. -/
theorem bernstein (X : Finset α) {d L : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hL : 0 ≤ L) :
    Pr p (fun A => d * (p * X.card) + L < |((A ∩ X).card : ℝ) - p * X.card|) ≤
      2 * Real.exp (-(d * L / 3)) := by
  set μ : ℝ := p * X.card
  have hμ : 0 ≤ μ := mul_nonneg hp (Nat.cast_nonneg _)
  have hup : Pr p (fun A => μ + (d * μ + L) < ((A ∩ X).card : ℝ)) ≤ Real.exp (-(d * L / 2)) := by
    refine (Pr_le_of_le hp hp1 _
      (fun A => Real.exp (d / 2 * (A ∩ X).card) * Real.exp (-(d / 2 * (μ + (d * μ + L)))))
      (fun A => by positivity) (fun A hA => ?_)).trans ?_
    · rw [← Real.exp_add]; apply Real.one_le_exp
      nlinarith
    · simp only [← mul_assoc]
      rw [← Finset.sum_mul]
      simp only [card_inter_eq_sum]
      refine (mul_le_mul_of_nonneg_right (mgf_le hp hp1 _) (Real.exp_pos _).le).trans ?_
      rw [sum_exp_ite, ← Real.exp_add, Real.exp_le_exp]
      have he : Real.exp (d / 2) - 1 ≤ d / 2 + (d / 2) ^ 2 := by
        have := Real.abs_exp_sub_one_sub_id_le (x := d / 2) (by rw [abs_of_pos] <;> linarith)
        linarith [(abs_le.1 this).2]
      have := mul_le_mul_of_nonneg_left he hμ
      have h2 : p * (X.card * (Real.exp (d / 2) - 1)) = μ * (Real.exp (d / 2) - 1) := by
        simp only [μ]; ring
      rw [h2]
      nlinarith [mul_nonneg hμ (sq_nonneg d)]
  have hlo : Pr p (fun A => ((A ∩ X).card : ℝ) < μ - (d * μ + L)) ≤ Real.exp (-(d * L / 2)) := by
    refine (Pr_le_of_le hp hp1 _
      (fun A => Real.exp (-(d / 2) * (A ∩ X).card) * Real.exp (d / 2 * (μ - (d * μ + L))))
      (fun A => by positivity) (fun A hA => ?_)).trans ?_
    · rw [← Real.exp_add]; apply Real.one_le_exp
      nlinarith
    · simp only [← mul_assoc]
      rw [← Finset.sum_mul]
      simp only [card_inter_eq_sum]
      refine (mul_le_mul_of_nonneg_right (mgf_le hp hp1 _) (Real.exp_pos _).le).trans ?_
      rw [sum_exp_ite, ← Real.exp_add, Real.exp_le_exp]
      have he : Real.exp (-(d / 2)) - 1 ≤ -(d / 2) + (d / 2) ^ 2 := by
        have := Real.abs_exp_sub_one_sub_id_le (x := -(d / 2))
          (by rw [abs_neg, abs_of_pos] <;> linarith)
        have := (abs_le.1 this).2
        nlinarith
      have := mul_le_mul_of_nonneg_left he hμ
      have h2 : p * (X.card * (Real.exp (-(d / 2)) - 1)) = μ * (Real.exp (-(d / 2)) - 1) := by
        simp only [μ]; ring
      rw [h2]
      nlinarith [mul_nonneg hμ (sq_nonneg d)]
  calc _ ≤ Pr p (fun A => μ + (d * μ + L) < ((A ∩ X).card : ℝ) ∨
        ((A ∩ X).card : ℝ) < μ - (d * μ + L)) := by
        refine Pr_mono hp hp1 fun A hA => ?_
        rcases lt_abs.1 hA with h | h
        · left; linarith
        · right; linarith
    _ ≤ _ := Pr_or_le hp hp1 _ _
    _ ≤ 2 * Real.exp (-(d * L / 2)) := by linarith
    _ ≤ _ := by
        have : 0 ≤ d * L := by positivity
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)

/-- Lemma D.3 (Chernoff tail) for `∑_{a ∈ A} c a` with weights `c a ∈ [0,1]`. -/
theorem chernoff (c : α → ℝ) (hc0 : ∀ a, 0 ≤ c a) (hc1 : ∀ a, c a ≤ 1) {s : ℝ}
    (hs : Real.exp 2 * (p * ∑ a, c a) ≤ s) :
    Pr p (fun A => s ≤ ∑ a ∈ A, c a) ≤ Real.exp (-s) := by
  refine (Pr_le_of_le hp hp1 _ (fun A => Real.exp (∑ a ∈ A, 2 * c a) * Real.exp (-(2 * s)))
      (fun A => by positivity) (fun A hA => ?_)).trans ?_
  · rw [← Real.exp_add, ← Finset.mul_sum]; apply Real.one_le_exp; linarith
  · simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (mgf_le hp hp1 _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    -- convexity of `exp` on `[0,2]`
    have hconv : ∀ a, Real.exp (2 * c a) - 1 ≤ c a * (Real.exp 2 - 1) := by
      intro a
      have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
        (sub_nonneg.2 (hc1 a)) (hc0 a) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
      rw [mul_comm 2 (c a)]
      linarith
    have h1 : ∑ a, (Real.exp (2 * c a) - 1) ≤ (∑ a, c a) * (Real.exp 2 - 1) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => hconv a
    have h2 := mul_le_mul_of_nonneg_left h1 hp
    have h3 : 0 ≤ p * ∑ a, c a := mul_nonneg hp (Finset.sum_nonneg fun a _ => hc0 a)
    nlinarith

end Basic

end ThreeState

end Cnmc
