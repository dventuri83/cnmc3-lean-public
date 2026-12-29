/-
# The inner product over `F_p^2` as a strong two-source extractor, with output reduced mod `M`

This is the extractor used in place of `snmExt` in the proof of Theorem 11.2.20 of
[Chattopadhyay's thesis]: there it is used only as a strong two-source extractor.
-/
import Pseudorandom.XorLemma
import Pseudorandom.ChorGoldreich

open Finset MeasureTheory
open scoped Pseudorandom

namespace NMExt

section ModM

variable (n m : ℕ+)

/-- The reduction `t ↦ t.val mod m`. -/
def redM (t : ZMod n) : ZMod m := (t.val : ZMod m)

/-- The weight `G(ψ) = (1/m) Σ_β |ĉ(β ∘ redM)(ψ)|`; it bounds the Fourier coefficients of every
indicator `1[redM t = z]`. -/
noncomputable def Gm (ψ : AddChar (ZMod n) ℂ) : ℝ :=
  (1 / (m : ℝ)) * ∑ β : AddChar (ZMod m) ℂ, ‖cft (β ∘ redM n m) ψ‖

lemma Gm_nonneg (ψ : AddChar (ZMod n) ℂ) : 0 ≤ Gm n m ψ := by
  unfold Gm; positivity

lemma sum_Gm : ∑ ψ, Gm n m ψ ≤ 6 * Real.log n + 6 := by
  unfold Gm
  rw [← mul_sum, sum_comm]
  have h : ∀ β : AddChar (ZMod m) ℂ, ∑ ψ, ‖cft (β ∘ redM n m) ψ‖ ≤ 6 * Real.log n + 6 := by
    intro β
    have := lemma44 n m β
    rw [dL1Norm_eq_sum_norm] at this
    exact this
  calc (1 / (m : ℝ)) * ∑ β : AddChar (ZMod m) ℂ, ∑ ψ, ‖cft (β ∘ redM n m) ψ‖
      ≤ (1 / (m : ℝ)) * ∑ _β : AddChar (ZMod m) ℂ, (6 * Real.log n + 6) := by
        gcongr with β; exact h β
    _ = 6 * Real.log n + 6 := by
        rw [sum_const, card_univ, AddChar.card_eq, ZMod.card, nsmul_eq_mul]
        field_simp

lemma cft_finset_sum {G ι : Type*} [AddCommGroup G] [Fintype G] (s : Finset ι)
    (f : ι → G → ℂ) (ψ : AddChar G ℂ) : cft (∑ i ∈ s, f i) ψ = ∑ i ∈ s, cft (f i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, cft_add, Pi.add_apply, ih]

lemma indicator_eq (z : ZMod m) :
    (fun t : ZMod n => if redM n m t = z then (1 : ℂ) else 0) =
      ∑ β : AddChar (ZMod m) ℂ, ((1 / (m : ℂ)) * β (-z)) • (β ∘ redM n m) := by
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  have h := AddChar.sum_apply_eq_ite (redM n m t - z)
  simp only [sub_eq_zero, ZMod.card] at h
  have h2 : ∑ β : AddChar (ZMod m) ℂ, 1 / (m : ℂ) * β (-z) * β (redM n m t) =
      1 / (m : ℂ) * ∑ β : AddChar (ZMod m) ℂ, β (redM n m t - z) := by
    rw [mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
  rw [h2, h]
  split_ifs <;> simp

lemma norm_cft_indicator_le (z : ZMod m) (ψ : AddChar (ZMod n) ℂ) :
    ‖cft (fun t : ZMod n => if redM n m t = z then (1 : ℂ) else 0) ψ‖ ≤ Gm n m ψ := by
  rw [indicator_eq, cft_finset_sum]
  unfold Gm
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun β _ => ?_)
  rw [cft_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, AddChar.norm_apply, mul_one,
    norm_div, norm_one, Complex.norm_natCast]

/-- `Σ_z |#{t : redM t = z}/n - 1/m| ≤ m/n`. -/
lemma sum_fiber_dev :
    ∑ z : ZMod m, |((univ.filter fun t : ZMod n => redM n m t = z).card : ℝ) / n - 1 / m| ≤
      (m : ℝ) / n := by
  have h := bound_on_apply_uniform n m
  rw [dL1Norm_eq_sum_norm] at h
  convert h using 2 with z
  simp [redM, transfer, Uniform, div_eq_mul_inv]

/-- The deviation of the reduction mod `m` of a real weight `a` on `ZMod n` from the uniform law,
bounded by its nontrivial Fourier coefficients. -/
lemma dev_modM_le (a : ZMod n → ℝ) :
    ∑ z : ZMod m, |∑ t, (if redM n m t = z then a t else 0) - (∑ t, a t) / m| ≤
      m * ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0),
          Gm n m ψ * ‖∑ t, (a t : ℂ) * ψ t‖ + |∑ t, a t| * ((m : ℝ) / n) := by
  set A := ∑ t, a t
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  -- the centred weight
  set b : ZMod n → ℝ := fun t => a t - A / n
  have hb : ∀ ψ : AddChar (ZMod n) ℂ, ψ ≠ 0 → ∑ t, (b t : ℂ) * ψ t = ∑ t, (a t : ℂ) * ψ t := by
    intro ψ hψ
    simp only [b, Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum,
      AddChar.sum_eq_zero_iff_ne_zero.2 hψ, mul_zero, sub_zero]
  have hb0 : ∑ t, (b t : ℂ) = 0 := by
    simp only [b, Complex.ofReal_sub, sum_sub_distrib, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul]
    push_cast
    field_simp
    simp [A]
  have key : ∀ z : ZMod m, |∑ t, (if redM n m t = z then b t else 0)| ≤
      ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0),
        Gm n m ψ * ‖∑ t, (a t : ℂ) * ψ t‖ := by
    intro z
    set h : ZMod n → ℂ := fun t => if redM n m t = z then (1 : ℂ) else 0
    have e1 : ((∑ t, (if redM n m t = z then b t else 0) : ℝ) : ℂ) = ∑ t, (b t : ℂ) * h t := by
      push_cast; refine sum_congr rfl fun t _ => ?_; simp only [h]; split_ifs <;> simp
    have e2 : ∑ t, (b t : ℂ) * h t = ∑ ψ, cft h ψ * ∑ t, (b t : ℂ) * ψ t := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← cft_inversion h t, mul_sum]
      refine sum_congr rfl fun ψ _ => ?_; ring
    have e3 : ∑ ψ, cft h ψ * ∑ t, (b t : ℂ) * ψ t =
        ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0),
          cft h ψ * ∑ t, (a t : ℂ) * ψ t := by
      rw [← sum_filter_add_sum_filter_not univ (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0)]
      have : ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ¬ψ ≠ 0),
          cft h ψ * ∑ t, (b t : ℂ) * ψ t = 0 := by
        refine sum_eq_zero fun ψ hψ => ?_
        simp only [mem_filter, not_not] at hψ
        rw [hψ.2]; simp [hb0]
      rw [this, add_zero]
      exact sum_congr rfl fun ψ hψ => by rw [hb ψ (mem_filter.1 hψ).2]
    have e0 : |∑ t, (if redM n m t = z then b t else 0)| =
        ‖((∑ t, (if redM n m t = z then b t else 0) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [e0, e1, e2, e3]
    refine (norm_sum_le _ _).trans (sum_le_sum fun ψ _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_cft_indicator_le n m z ψ) (norm_nonneg _)
  have split : ∀ z : ZMod m, ∑ t, (if redM n m t = z then a t else 0) - A / m =
      ∑ t, (if redM n m t = z then b t else 0) +
        A * (((univ.filter fun t : ZMod n => redM n m t = z).card : ℝ) / n - 1 / m) := by
    intro z
    simp only [b, ← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  calc ∑ z : ZMod m, |∑ t, (if redM n m t = z then a t else 0) - A / m|
      ≤ ∑ z : ZMod m, (∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0),
          Gm n m ψ * ‖∑ t, (a t : ℂ) * ψ t‖ +
          |A| * |((univ.filter fun t : ZMod n => redM n m t = z).card : ℝ) / n - 1 / m|) := by
        refine sum_le_sum fun z _ => ?_
        rw [split, ← abs_mul]
        exact (abs_add_le _ _).trans (add_le_add (key z) le_rfl)
    _ ≤ m * ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0),
          Gm n m ψ * ‖∑ t, (a t : ℂ) * ψ t‖ + |A| * ((m : ℝ) / n) := by
        rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_fiber_dev n m) (abs_nonneg _))

end ModM

section Parseval

open ComplexConjugate

variable {α : Type*} [Fintype α] [Field α] [DecidableEq α]

lemma sum_char_IP (χ : AddChar α ℂ) (h : χ.IsNontrivial) (d : α × α) :
    ∑ y : α × α, χ (IP d y) = if d = 0 then (Fintype.card (α × α) : ℂ) else 0 := by
  have e : ∀ y, χ (IP d y) = (χ.inner_product_equiv h d) y := fun _ => rfl
  simp_rw [e]
  classical
  rw [AddChar.sum_eq_ite]
  have hz : χ.inner_product_equiv h 0 = 0 := by
    ext y; change χ (IP 0 y) = 1; simp
  have : (χ.inner_product_equiv h d = 0) ↔ d = 0 := by
    rw [← hz]; exact (χ.inner_product_equiv h).injective.eq_iff
  by_cases hd : d = 0
  · simp [hd, hz]
  · rw [if_neg (by rwa [this]), if_neg hd]

/-- Parseval for the inner product: `Σ_y |Σ_w μ(w) χ(⟨w,y⟩)|² = |α|² Σ_w μ(w)²`. -/
lemma parseval_IP (χ : AddChar α ℂ) (h : χ.IsNontrivial) (μ : α × α → ℝ) :
    ∑ y : α × α, ‖∑ w, (μ w : ℂ) * χ (IP w y)‖ ^ 2 =
      (Fintype.card α : ℝ) ^ 2 * ∑ w, μ w ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp_rw [hsq]
  simp only [map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  have hc : ∀ w w' y : α × α, (μ w : ℂ) * χ (IP w y) * ((μ w' : ℂ) * conj (χ (IP w' y))) =
      (μ w : ℂ) * μ w' * χ (IP (w - w') y) := by
    intro w w' y
    rw [← AddChar.map_neg_eq_conj, LinearMap.map_sub₂, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [hc]
  rw [sum_comm]
  conv_lhs => arg 2; ext w; rw [sum_comm]
  have : ∀ w w' : α × α, ∑ y : α × α, (μ w : ℂ) * μ w' * χ (IP (w - w') y) =
      if w = w' then (μ w : ℂ) ^ 2 * (Fintype.card (α × α) : ℂ) else 0 := by
    intro w w'
    rw [← mul_sum, sum_char_IP χ h]
    by_cases hw : w = w'
    · subst hw; simp; ring
    · rw [if_neg (sub_ne_zero.2 hw), if_neg hw, mul_zero]
  simp_rw [this]
  simp only [sum_ite_eq', mem_univ, if_true, ← sum_mul, Fintype.card_prod, Nat.cast_mul]
  rw [sum_mul]; refine sum_congr rfl fun _ _ => ?_; ring

/-- The bias against a uniform `y ∈ S`, by Cauchy-Schwarz and Parseval. -/
lemma bias_le_l2 (χ : AddChar α ℂ) (h : χ.IsNontrivial) (μ : α × α → ℝ) (S : Finset (α × α))
    (hS : S.Nonempty) :
    ∑ y ∈ S, (1 / (#S : ℝ)) * ‖∑ w, (μ w : ℂ) * χ (IP w y)‖ ≤
      (Fintype.card α : ℝ) / Real.sqrt #S * Real.sqrt (∑ w, μ w ^ 2) := by
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  set F : α × α → ℝ := fun y => ‖∑ w, (μ w : ℂ) * χ (IP w y)‖
  have cs : (∑ y ∈ S, 1 * F y) ^ 2 ≤ (∑ y ∈ S, (1 : ℝ) ^ 2) * ∑ y ∈ S, F y ^ 2 :=
    sum_mul_sq_le_sq_mul_sq S _ _
  have hall : ∑ y ∈ S, F y ^ 2 ≤ (Fintype.card α : ℝ) ^ 2 * ∑ w, μ w ^ 2 := by
    rw [← parseval_IP χ h μ]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at cs
  have h1 : ∑ y ∈ S, F y ≤ Real.sqrt #S * ((Fintype.card α : ℝ) * Real.sqrt (∑ w, μ w ^ 2)) := by
    have h0 : 0 ≤ ∑ y ∈ S, F y := sum_nonneg fun _ _ => norm_nonneg _
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Fintype.card α),
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (cs.trans (mul_le_mul_of_nonneg_left hall hS0.le))
  rw [← mul_sum]
  have hsq : Real.sqrt (#S : ℝ) ^ 2 = (#S : ℝ) := Real.sq_sqrt hS0.le
  have hsp : 0 < Real.sqrt (#S : ℝ) := Real.sqrt_pos.2 hS0
  calc 1 / (#S : ℝ) * ∑ y ∈ S, F y
      ≤ 1 / (#S : ℝ) * (Real.sqrt #S * ((Fintype.card α : ℝ) * Real.sqrt (∑ w, μ w ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (Fintype.card α : ℝ) / Real.sqrt #S * Real.sqrt (∑ w, μ w ^ 2) := by
        set r := Real.sqrt (#S : ℝ)
        rw [← hsq]; field_simp

/-- The trivial bound on the bias. -/
lemma bias_le_l1 (χ : AddChar α ℂ) (μ : α × α → ℝ) (S : Finset (α × α)) :
    ∑ y ∈ S, (1 / (#S : ℝ)) * ‖∑ w, (μ w : ℂ) * χ (IP w y)‖ ≤ ∑ w, |μ w| := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [sum_empty]; exact sum_nonneg fun _ _ => abs_nonneg _
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have : ∀ y, ‖∑ w, (μ w : ℂ) * χ (IP w y)‖ ≤ ∑ w, |μ w| := fun y =>
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun w _ => by
      rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]))
  calc ∑ y ∈ S, (1 / (#S : ℝ)) * ‖∑ w, (μ w : ℂ) * χ (IP w y)‖
      ≤ ∑ y ∈ S, (1 / (#S : ℝ)) * ∑ w, |μ w| :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (this y) (by positivity)
    _ = ∑ w, |μ w| := by rw [sum_const, nsmul_eq_mul]; field_simp

end Parseval

lemma sum_push {X Y R : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [CommSemiring R]
    (f : X → Y) (c : X → R) (g : Y → R) :
    ∑ y, (∑ x, if f x = y then c x else 0) * g y = ∑ x, c x * g (f x) := by
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]; simp

section Main

variable (n m : ℕ+) [Fact (n : ℕ).Prime]

/-- The inner product extractor with output reduced mod `m`, against a uniform `y ∈ S`:
the summed deviation is bounded by the nontrivial biases `ε`. Here `μ w v` is the joint weight of
the source `W` and of any side information `V`. -/
lemma ip_dev {V : Type*} [Fintype V] (μ : ZMod n × ZMod n → V → ℝ) (hμ : ∀ w v, 0 ≤ μ w v)
    (S : Finset (ZMod n × ZMod n)) (hS : S.Nonempty) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ ψ : AddChar (ZMod n) ℂ, ψ ≠ 0 →
      ∑ v, ∑ y ∈ S, (1 / (#S : ℝ)) * ‖∑ w, (μ w v : ℂ) * ψ (IP w y)‖ ≤ ε) :
    ∑ v, ∑ y ∈ S, (1 / (#S : ℝ)) * ∑ z : ZMod m,
        |∑ w, (if redM n m (IP w y) = z then μ w v else 0) - (∑ w, μ w v) / m| ≤
      m * (6 * Real.log n + 6) * ε + (∑ v, ∑ w, μ w v) * ((m : ℝ) / n) := by
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have hm : (0 : ℝ) < m := by exact_mod_cast m.pos
  -- the law of `⟨W, y⟩` given `V = v`
  set a : V → ZMod n × ZMod n → ZMod n → ℝ :=
    fun v y t => ∑ w, if IP w y = t then μ w v else 0
  have e1 : ∀ v y z, ∑ t, (if redM n m t = z then a v y t else 0) =
      ∑ w, (if redM n m (IP w y) = z then μ w v else 0) := by
    intro v y z
    have := sum_push (fun w => IP w y) (fun w => μ w v)
      (fun t => if redM n m t = z then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at this
    rw [← this]
  have e2 : ∀ v y, ∑ t, a v y t = ∑ w, μ w v := by
    intro v y
    have := sum_push (fun w => IP w y) (fun w => μ w v) (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [← this]
  have e3 : ∀ v y (ψ : AddChar (ZMod n) ℂ), ∑ t, (a v y t : ℂ) * ψ t =
      ∑ w, (μ w v : ℂ) * ψ (IP w y) := by
    intro v y ψ
    rw [← sum_push (fun w => IP w y) (fun w => (μ w v : ℂ)) (fun t => ψ t)]
    refine sum_congr rfl fun t _ => ?_
    simp only [a]; push_cast
    congr 1; refine sum_congr rfl fun w _ => ?_; split_ifs <;> simp
  have step : ∀ v y, ∑ z : ZMod m,
      |∑ w, (if redM n m (IP w y) = z then μ w v else 0) - (∑ w, μ w v) / m| ≤
      m * ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0),
          Gm n m ψ * ‖∑ w, (μ w v : ℂ) * ψ (IP w y)‖ + (∑ w, μ w v) * ((m : ℝ) / n) := by
    intro v y
    have h := dev_modM_le n m (a v y)
    simp_rw [e1, e2, e3] at h
    rwa [abs_of_nonneg (sum_nonneg fun w _ => hμ w v)] at h
  have hG : ∀ ψ, 0 ≤ Gm n m ψ := Gm_nonneg n m
  calc ∑ v, ∑ y ∈ S, (1 / (#S : ℝ)) * ∑ z : ZMod m,
        |∑ w, (if redM n m (IP w y) = z then μ w v else 0) - (∑ w, μ w v) / m|
      ≤ ∑ v, ∑ y ∈ S, (1 / (#S : ℝ)) * (m * ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0),
          Gm n m ψ * ‖∑ w, (μ w v : ℂ) * ψ (IP w y)‖ + (∑ w, μ w v) * ((m : ℝ) / n)) :=
        sum_le_sum fun v _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (step v y) (by positivity)
    _ = m * ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0), Gm n m ψ *
          (∑ v, ∑ y ∈ S, (1 / (#S : ℝ)) * ‖∑ w, (μ w v : ℂ) * ψ (IP w y)‖) +
          (∑ v, ∑ w, μ w v) * ((m : ℝ) / n) := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1
        · symm
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun y _ => sum_congr rfl fun ψ _ => by ring
        · rw [sum_mul]
          refine sum_congr rfl fun v _ => ?_
          rw [sum_const, nsmul_eq_mul]
          field_simp
    _ ≤ m * ∑ ψ ∈ univ.filter (fun ψ : AddChar (ZMod n) ℂ => ψ ≠ 0), Gm n m ψ * ε +
          (∑ v, ∑ w, μ w v) * ((m : ℝ) / n) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun ψ hψ =>
          mul_le_mul_of_nonneg_left (hε ψ (mem_filter.1 hψ).2) (hG ψ)) hm.le) le_rfl
    _ ≤ m * ((6 * Real.log n + 6) * ε) + (∑ v, ∑ w, μ w v) * ((m : ℝ) / n) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hm.le) le_rfl
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun ψ _ _ => hG ψ).trans (sum_Gm n m)) hε0
    _ = m * (6 * Real.log n + 6) * ε + (∑ v, ∑ w, μ w v) * ((m : ℝ) / n) := by ring

end Main

end NMExt
