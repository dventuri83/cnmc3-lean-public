/-
# Theorem 11.2.20 of [Chattopadhyay's thesis]: the non-malleable extractor for tampering
functions without fixed points

`nmExt(x₁, …, x₈, y) = ⟨ext₁(x₁, …, x₈), y⟩ mod M`, where
`ext₁(x) = Σ_{i=0,1} (enc x_{4i+1} + enc x_{4i+2}) ⊙ (enc x_{4i+3} + enc x_{4i+4})`,
`enc x = (x, x⁴ + x² + x)` and `⊙` is the coordinatewise product of `F_p²`. In the thesis the outer
function is the seeded non-malleable extractor `snmExt` of its Theorem 11.2.8, but the proof uses
only that `snmExt` is a strong two-source extractor, and the inner product (`IPExt.lean`) is one.
-/
import Pseudorandom.NMExt.Encoded19
import Pseudorandom.NMExt.IPExt

open Finset

namespace NMExt

open SumProduct4

section Defs

variable (n : ℕ+) [Fact (n : ℕ).Prime]

/-- `enc x = (x, x⁴ + x² + x)`. -/
def enc (x : ZMod n) : ZMod n × ZMod n := (x, E x)

/-- `ext₁` of the thesis (indices from `0`); the product of `ZMod n × ZMod n` is coordinatewise. -/
def ext1 (x : Fin 8 → ZMod n) : ZMod n × ZMod n :=
  (enc n (x 0) + enc n (x 1)) * (enc n (x 2) + enc n (x 3)) +
    (enc n (x 4) + enc n (x 5)) * (enc n (x 6) + enc n (x 7))

/-- The non-malleable extractor, with output in `ZMod M`. -/
def nmExt (M : ℕ+) (x : Fin 8 → ZMod n) (y : ZMod n × ZMod n) : ZMod M :=
  redM n M (IP (ext1 n x) y)

end Defs

section Reduction

variable (n M : ℕ+)

/-- The joint weight of `(W, V)` = `(ext₁ x, ext₁ (f x))` under the weight `c`. -/
noncomputable def jointW {X : Type*} [Fintype X] (c : X → ℝ) (W V : X → ZMod n × ZMod n)
    (w v : ZMod n × ZMod n) : ℝ :=
  ∑ x, if W x = w ∧ V x = v then c x else 0

lemma sum_jointW {X : Type*} [Fintype X] (c : X → ℝ) (W V : X → ZMod n × ZMod n)
    (G : ZMod n × ZMod n → ZMod n × ZMod n → ℝ) :
    ∑ x, c x * G (W x) (V x) = ∑ v, ∑ w, jointW n c W V w v * G w v := by
  have h := sum_push (fun x => (W x, V x)) c (fun q => G q.1 q.2)
  rw [← h, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  simp only [jointW, Prod.mk.injEq]

/-- Data processing: the distance of `(Z, Z')` from `(U, Z')`, with `Z = ⟨W, y⟩ mod M` and
`Z' = ⟨V, g(y)⟩ mod M`, is at most the summed deviation of `(Z, V, y)` from `(U, V, y)`. -/
lemma sd_reduction {X : Type*} [Fintype X] (c : X → ℝ) (W V : X → ZMod n × ZMod n)
    (S : Finset (ZMod n × ZMod n)) (g : ZMod n × ZMod n → ZMod n × ZMod n) :
    ∑ z : ZMod M, ∑ z' : ZMod M,
      |(∑ x, ∑ y ∈ S, if redM n M (IP (W x) y) = z ∧ redM n M (IP (V x) (g y)) = z' then
            c x / #S else 0) -
        1 / (M : ℝ) * ∑ x, ∑ y ∈ S, if redM n M (IP (V x) (g y)) = z' then c x / #S else 0| ≤
    ∑ v, ∑ y ∈ S, (1 / (#S : ℝ)) * ∑ z : ZMod M,
      |∑ w, (if redM n M (IP w y) = z then jointW n c W V w v else 0) -
        (∑ w, jointW n c W V w v) / M| := by
  set μ := jointW n c W V
  set D : ZMod n × ZMod n → ZMod n × ZMod n → ZMod M → ℝ := fun v y z =>
    ∑ w, (if redM n M (IP w y) = z then μ w v else 0) - (∑ w, μ w v) / M
  have key : ∀ z z', (∑ x, ∑ y ∈ S, if redM n M (IP (W x) y) = z ∧
        redM n M (IP (V x) (g y)) = z' then c x / #S else 0) -
      1 / (M : ℝ) * ∑ x, ∑ y ∈ S, (if redM n M (IP (V x) (g y)) = z' then c x / #S else 0) =
      ∑ y ∈ S, (1 / (#S : ℝ)) * ∑ v, (if redM n M (IP v (g y)) = z' then D v y z else 0) := by
    intro z z'
    have h1 : ∀ y, ∑ x, (if redM n M (IP (W x) y) = z ∧ redM n M (IP (V x) (g y)) = z' then
        c x / #S else 0) = (1 / (#S : ℝ)) * ∑ v, ∑ w, μ w v *
          ((if redM n M (IP w y) = z then 1 else 0) * (if redM n M (IP v (g y)) = z' then 1 else 0)) := by
      intro y
      rw [← sum_jointW, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> simp_all [div_eq_mul_inv, mul_comm]
    have h2 : ∀ y, ∑ x, (if redM n M (IP (V x) (g y)) = z' then c x / #S else 0) =
        (1 / (#S : ℝ)) * ∑ v, ∑ w, μ w v * (if redM n M (IP v (g y)) = z' then 1 else 0) := by
      intro y
      rw [← sum_jointW n c W V (fun _ v => if redM n M (IP v (g y)) = z' then 1 else 0), mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> simp [div_eq_mul_inv, mul_comm]
    rw [sum_comm, sum_comm (s := univ) (t := S)]
    simp_rw [h1, h2, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
    simp only [D, ← mul_sum, ← sum_mul]
    split_ifs <;> simp [sum_ite, sum_sub_distrib] <;> ring_nf <;> simp [mul_sum, sum_mul] <;> ring_nf
  simp_rw [key]
  have hS : (0 : ℝ) ≤ 1 / (#S : ℝ) := by positivity
  calc ∑ z : ZMod M, ∑ z' : ZMod M,
        |∑ y ∈ S, (1 / (#S : ℝ)) * ∑ v, (if redM n M (IP v (g y)) = z' then D v y z else 0)|
      ≤ ∑ z : ZMod M, ∑ z' : ZMod M, ∑ y ∈ S, (1 / (#S : ℝ)) *
          ∑ v, (if redM n M (IP v (g y)) = z' then |D v y z| else 0) := by
        refine sum_le_sum fun z _ => sum_le_sum fun z' _ => (abs_sum_le_sum_abs _ _).trans ?_
        refine sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_nonneg hS]
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hS
        exact sum_le_sum fun v _ => by split_ifs <;> simp
    _ = ∑ z : ZMod M, ∑ y ∈ S, (1 / (#S : ℝ)) * ∑ v, |D v y z| := by
        refine sum_congr rfl fun z _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun v _ => ?_
        rw [sum_ite_eq]; simp
    _ = ∑ v, ∑ y ∈ S, (1 / (#S : ℝ)) * ∑ z : ZMod M, |D v y z| := by
        simp_rw [mul_sum]
        rw [sum_comm, sum_comm (s := univ) (t := S)]
        exact sum_congr rfl fun y _ => sum_comm

end Reduction

section Bias

variable (n : ℕ+)

/-- The bias of a weight `ν(w, v)` against a uniform `y ∈ S`, for the character `ψ`. -/
noncomputable def biasS (S : Finset (ZMod n × ZMod n)) (ψ : AddChar (ZMod n) ℂ)
    (ν : ZMod n × ZMod n → ZMod n × ZMod n → ℝ) : ℝ :=
  ∑ v, ∑ y ∈ S, (1 / (#S : ℝ)) * ‖∑ w, (ν w v : ℂ) * ψ (IP w y)‖

variable {n}

lemma biasS_nonneg (S : Finset (ZMod n × ZMod n)) (ψ : AddChar (ZMod n) ℂ)
    (ν : ZMod n × ZMod n → ZMod n × ZMod n → ℝ) : 0 ≤ biasS n S ψ ν := by
  unfold biasS; positivity

lemma biasS_add (S : Finset (ZMod n × ZMod n)) (ψ : AddChar (ZMod n) ℂ)
    (ν₁ ν₂ : ZMod n × ZMod n → ZMod n × ZMod n → ℝ) :
    biasS n S ψ (fun w v => ν₁ w v + ν₂ w v) ≤ biasS n S ψ ν₁ + biasS n S ψ ν₂ := by
  unfold biasS
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  push_cast
  simp only [add_mul, sum_add_distrib]
  exact norm_add_le _ _

lemma biasS_sum {ι : Type*} (S : Finset (ZMod n × ZMod n)) (ψ : AddChar (ZMod n) ℂ) (t : Finset ι)
    (ν : ι → ZMod n × ZMod n → ZMod n × ZMod n → ℝ) :
    biasS n S ψ (fun w v => ∑ i ∈ t, ν i w v) ≤ ∑ i ∈ t, biasS n S ψ (ν i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [biasS]
  | insert i t hi ih =>
    simp only [sum_insert hi]
    exact (biasS_add S ψ _ _).trans (add_le_add le_rfl ih)

lemma biasS_smul (S : Finset (ZMod n × ZMod n)) (ψ : AddChar (ZMod n) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (ν : ZMod n × ZMod n → ZMod n × ZMod n → ℝ) :
    biasS n S ψ (fun w v => c * ν w v) = c * biasS n S ψ ν := by
  unfold biasS
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  push_cast
  simp_rw [mul_assoc, ← mul_sum]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  ring

lemma biasS_le_L1 [Fact (n : ℕ).Prime] (S : Finset (ZMod n × ZMod n)) (ψ : AddChar (ZMod n) ℂ)
    (ν : ZMod n × ZMod n → ZMod n × ZMod n → ℝ) :
    biasS n S ψ ν ≤ ∑ v, ∑ w, |ν w v| :=
  sum_le_sum fun v _ => bias_le_l1 ψ (fun w => ν w v) S

lemma biasS_le_L2 [Fact (n : ℕ).Prime] (S : Finset (ZMod n × ZMod n)) (hS : S.Nonempty)
    (ψ : AddChar (ZMod n) ℂ) (hψ : ψ ≠ 0) (ν : ZMod n × ZMod n → ZMod n × ZMod n → ℝ) :
    biasS n S ψ ν ≤ (n : ℝ) / Real.sqrt #S * ∑ v, Real.sqrt (∑ w, ν w v ^ 2) := by
  unfold biasS
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  have h := bias_le_l2 ψ ((AddChar.isNontrivial_iff_ne_trivial _).2 hψ) (fun w => ν w v) S hS
  rwa [ZMod.card] at h

/-- The count of `x ∈ Q` with `(W x, V x) = (w, v)`. -/
noncomputable def cntW {X : Type*} (Q : Finset X) (W V : X → ZMod n × ZMod n)
    (w v : ZMod n × ZMod n) : ℝ :=
  #(Q.filter fun x => W x = w ∧ V x = v)

lemma sum_cntW {X : Type*} (Q : Finset X) (W V : X → ZMod n × ZMod n) :
    ∑ v, ∑ w, cntW Q W V w v = #Q := by
  classical
  simp only [cntW]
  have : ∀ v, ∑ w, (#(Q.filter fun x => W x = w ∧ V x = v) : ℝ) = #(Q.filter fun x => V x = v) := by
    intro v
    rw [← Nat.cast_sum]
    congr 1
    rw [← card_biUnion]
    · congr 1; ext x; simp
    · intro w _ w' _ hww'
      exact disjoint_filter.2 fun x _ h1 h2 => hww' (h1.1.symm.trans h2.1)
  simp_rw [this]
  rw [← Nat.cast_sum, ← card_biUnion]
  · congr 2; ext x; simp
  · intro v _ v' _ hvv'
    exact disjoint_filter.2 fun x _ h1 h2 => hvv' (h1.symm.trans h2)

/-- **Conditioning on a heavy fiber.** If the classes of `R` in `Q` have size at least `T`, `V` is
constant on each class and `W` is injective on it, then `Σ_v ‖cnt(·, v)‖₂ ≤ |Q| / √T`. -/
lemma heavy_L2 {X ρ : Type*} [DecidableEq ρ] (Q : Finset X) (R : X → ρ)
    (W V : X → ZMod n × ZMod n) (T : ℕ) (hT : 0 < T)
    (hV : ∀ x ∈ Q, ∀ x' ∈ Q, R x = R x' → V x = V x')
    (hW : ∀ x ∈ Q, ∀ x' ∈ Q, R x = R x' → W x = W x' → x = x')
    (hcls : ∀ x ∈ Q, T ≤ #(Q.filter fun x' => R x' = R x)) :
    ∑ v, Real.sqrt (∑ w, cntW Q W V w v ^ 2) ≤ #Q / Real.sqrt T := by
  classical
  have hT0 : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.2 (by exact_mod_cast hT)
  -- the count of a class
  set k : ρ → ZMod n × ZMod n → ℕ := fun r v => #(Q.filter fun x => R x = r ∧ V x = v)
  set c : ρ → ZMod n × ZMod n → ZMod n × ZMod n → ℝ := fun r v w =>
    #(Q.filter fun x => R x = r ∧ W x = w ∧ V x = v)
  have hsplit : ∀ v w, cntW Q W V w v = ∑ r ∈ Q.image R, c r v w := by
    intro v w
    simp only [cntW, c]
    rw [← Nat.cast_sum, ← card_biUnion]
    · congr 2; ext x; simp only [mem_filter, mem_biUnion, mem_image]
      constructor
      · rintro ⟨hx, h⟩; exact ⟨R x, ⟨x, hx, rfl⟩, hx, rfl, h⟩
      · rintro ⟨r, _, hx, _, h⟩; exact ⟨hx, h⟩
    · intro r _ r' _ hrr'
      exact disjoint_filter.2 fun x _ h1 h2 => hrr' (h1.1.symm.trans h2.1)
  -- `c r v ·` is `0`/`1`-valued
  have h01 : ∀ r v w, c r v w ≤ 1 := by
    intro r v w
    simp only [c]
    exact_mod_cast card_le_one.2 fun x hx x' hx' => by
      simp only [mem_filter] at hx hx'
      exact hW x hx.1 x' hx'.1 (hx.2.1.trans hx'.2.1.symm) (hx.2.2.1.trans hx'.2.2.1.symm)
  have hc0 : ∀ r v w, 0 ≤ c r v w := fun _ _ _ => Nat.cast_nonneg _
  have hcsum : ∀ r v, ∑ w, c r v w = k r v := by
    intro r v
    simp only [c, k]
    rw [← Nat.cast_sum, ← card_biUnion]
    · congr 2; ext x; simp
    · intro w _ w' _ hww'
      exact disjoint_filter.2 fun x _ h1 h2 => hww' (h1.2.1.symm.trans h2.2.1)
  have hsq : ∀ r v, ∑ w, c r v w ^ 2 ≤ Real.sqrt (k r v) ^ 2 := by
    intro r v
    rw [Real.sq_sqrt (Nat.cast_nonneg _), ← hcsum]
    exact sum_le_sum fun w _ => by nlinarith [h01 r v w, hc0 r v w]
  -- a nonempty class meets `V = v` in all or nothing
  have hk : ∀ r v, Real.sqrt (k r v) ≤ k r v / Real.sqrt T := by
    intro r v
    rcases Nat.eq_zero_or_pos (k r v) with h0 | hpos
    · rw [h0]; simp
    obtain ⟨x, hx⟩ := card_pos.1 hpos
    simp only [mem_filter] at hx
    have hkT : T ≤ k r v := by
      refine (hcls x hx.1).trans (card_le_card fun x' hx' => ?_)
      simp only [mem_filter] at hx' ⊢
      refine ⟨hx'.1, hx'.2.trans hx.2.1, ?_⟩
      rw [← hx.2.2]; exact hV x' hx'.1 x hx.1 hx'.2
    have h1 : (T : ℝ) ≤ k r v := by exact_mod_cast hkT
    have hks : Real.sqrt T ≤ Real.sqrt (k r v) := Real.sqrt_le_sqrt h1
    rw [le_div_iff₀ hT0]
    calc Real.sqrt (k r v) * Real.sqrt T ≤ Real.sqrt (k r v) * Real.sqrt (k r v) :=
          mul_le_mul_of_nonneg_left hks (Real.sqrt_nonneg _)
      _ = k r v := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hv : ∀ v, Real.sqrt (∑ w, cntW Q W V w v ^ 2) ≤
      ∑ r ∈ Q.image R, (k r v : ℝ) / Real.sqrt T := by
    intro v
    have hm := sum_sq_sum_le univ (Q.image R) (fun r w => c r v w) (fun r => Real.sqrt (k r v))
      (fun _ _ => Real.sqrt_nonneg _) (fun r _ => hsq r v)
    simp_rw [← hsplit] at hm
    calc Real.sqrt (∑ w, cntW Q W V w v ^ 2)
        ≤ ∑ r ∈ Q.image R, Real.sqrt (k r v) :=
          Real.sqrt_le_iff.2 ⟨sum_nonneg fun _ _ => Real.sqrt_nonneg _, hm⟩
      _ ≤ _ := sum_le_sum fun r _ => hk r v
  calc ∑ v, Real.sqrt (∑ w, cntW Q W V w v ^ 2)
      ≤ ∑ v, ∑ r ∈ Q.image R, (k r v : ℝ) / Real.sqrt T := sum_le_sum fun v _ => hv v
    _ = (∑ v, ∑ w, cntW Q W V w v) / Real.sqrt T := by
        rw [sum_div]
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_div]
        congr 1
        simp_rw [hsplit]
        rw [sum_comm]
        exact sum_congr rfl fun r _ => (hcsum r v).symm
    _ = #Q / Real.sqrt T := by rw [sum_cntW]

end Bias

section Heavy

variable {n : ℕ+} [Fact (n : ℕ).Prime]

/-- The partner of the source `j` in the first coordinate of `ext₁`: `x (pa j) + x (pb j)`. -/
def pa (j : Fin 8) : Fin 8 := ![2, 2, 0, 0, 6, 6, 4, 4] j
def pb (j : Fin 8) : Fin 8 := ![3, 3, 1, 1, 7, 7, 5, 5] j

lemma pa_ne (j : Fin 8) : pa j ≠ j := by fin_cases j <;> decide
lemma pb_ne (j : Fin 8) : pb j ≠ j := by fin_cases j <;> decide
lemma pa_ne_pb (j : Fin 8) : pa j ≠ pb j := by fin_cases j <;> decide

/-- Changing `x j` to `t` changes the first coordinate of `ext₁` by `(t - x j)(x (pa j) + x (pb j))`. -/
lemma ext1_fst (x : Fin 8 → ZMod n) :
    (ext1 n x).1 = (x 0 + x 1) * (x 2 + x 3) + (x 4 + x 5) * (x 6 + x 7) := by
  simp [ext1, enc]

lemma ext1_update (x : Fin 8 → ZMod n) (j : Fin 8) (t : ZMod n) :
    (ext1 n (Function.update x j t)).1 = (ext1 n x).1 + (t - x j) * (x (pa j) + x (pb j)) := by
  rw [ext1_fst, ext1_fst]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    simp (config := {decide := true}) only [Function.update_apply, pa, pb, if_true, if_false] <;>
    simp <;> ring

lemma eq_update_of_update_eq {x x' : Fin 8 → ZMod n} {j : Fin 8}
    (h : Function.update x j 0 = Function.update x' j 0) : x' = Function.update x j (x' j) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · have := congrFun h i
    simp only [Function.update_of_ne hi] at this
    rw [Function.update_of_ne hi, this]

/-- The degenerate part: `#{x ∈ Π S : x a + x b = 0} · |S a| ≤ |Π S|`. -/
lemma card_deg_mul_le (S : Fin 8 → Finset (ZMod n)) (a b : Fin 8) (hab : a ≠ b) :
    #((Fintype.piFinset S).filter fun x => x a + x b = 0) * #(S a) ≤ #(Fintype.piFinset S) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun q => Function.update q.1 a q.2) ?_ ?_
  · intro q hq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, Fintype.mem_piFinset] at hq ⊢
    intro i
    by_cases hi : i = a
    · subst hi; simpa using hq.2
    · rw [Function.update_of_ne hi]; exact hq.1.1 i
  · intro q hq q' hq' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter] at hq hq'
    have h2 : q.2 = q'.2 := by simpa using congrFun h a
    have hb : q.1 b = q'.1 b := by
      have := congrFun h b
      simp only at this
      rwa [Function.update_of_ne hab.symm, Function.update_of_ne hab.symm] at this
    have ha : q.1 a = q'.1 a := by
      have e1 := hq.1.2; have e2 := hq'.1.2
      rw [hb] at e1
      exact add_right_cancel (e1.trans e2.symm)
    refine Prod.ext (funext fun i => ?_) h2
    by_cases hi : i = a
    · subst hi; exact ha
    · have := congrFun h i
      simp only at this
      rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this

/-- **Case (b) of the thesis**: a piece `Π t` whose `j`-th factor is a union of fibers of `f j` of
size at least `T`. Conditioned on `(x_{-j}, f_j(x_j))`, `V` is fixed and `W` is uniform on at least
`T` values unless the partner `x (pa j) + x (pb j)` vanishes. -/
lemma heavy_piece (S9 : Finset (ZMod n × ZMod n)) (hS9 : S9.Nonempty) (ψ : AddChar (ZMod n) ℂ)
    (hψ : ψ ≠ 0) (f : Fin 8 → ZMod n → ZMod n) (t : Fin 8 → Finset (ZMod n)) (j : Fin 8) (T : ℕ)
    (hT : 0 < T) (hfib : ∀ s ∈ t j, T ≤ #((t j).filter fun s' => f j s' = f j s)) :
    biasS n S9 ψ (cntW (Fintype.piFinset t) (ext1 n) (fun x => ext1 n fun i => f i (x i))) ≤
      (n : ℝ) / Real.sqrt #S9 * (#(Fintype.piFinset t) / Real.sqrt T) +
        #((Fintype.piFinset t).filter fun x => x (pa j) + x (pb j) = 0) := by
  set Q := Fintype.piFinset t
  set W := ext1 n
  set V : (Fin 8 → ZMod n) → ZMod n × ZMod n := fun x => ext1 n fun i => f i (x i)
  set Q₁ := Q.filter fun x => x (pa j) + x (pb j) ≠ 0
  set Q₀ := Q.filter fun x => x (pa j) + x (pb j) = 0
  have hsplit : ∀ w v, cntW Q W V w v = cntW Q₁ W V w v + cntW Q₀ W V w v := by
    intro w v
    simp only [cntW, Q₁, Q₀, filter_filter]
    rw [← Nat.cast_add, ← card_union_of_disjoint]
    · congr 2; ext x; simp only [mem_filter, mem_union]; tauto
    · exact disjoint_filter.2 fun x _ h1 h2 => h1.1 h2.1
  have hb : biasS n S9 ψ (cntW Q W V) ≤ biasS n S9 ψ (cntW Q₁ W V) + biasS n S9 ψ (cntW Q₀ W V) := by
    have := biasS_add S9 ψ (cntW Q₁ W V) (cntW Q₀ W V)
    simp_rw [← hsplit] at this
    exact this
  -- the degenerate part
  have h0 : biasS n S9 ψ (cntW Q₀ W V) ≤ #Q₀ := by
    refine (biasS_le_L1 S9 ψ _).trans (le_of_eq ?_)
    have : ∀ v w, |cntW Q₀ W V w v| = cntW Q₀ W V w v := fun _ _ =>
      abs_of_nonneg (Nat.cast_nonneg _)
    simp_rw [this]
    exact sum_cntW Q₀ W V
  -- the nondegenerate part
  set R : (Fin 8 → ZMod n) → (Fin 8 → ZMod n) × ZMod n := fun x => (Function.update x j 0, f j (x j))
  have hRupd : ∀ x x', R x = R x' → x' = Function.update x j (x' j) ∧ f j (x j) = f j (x' j) :=
    fun x x' h => ⟨eq_update_of_update_eq (Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2⟩
  have hV : ∀ x ∈ Q₁, ∀ x' ∈ Q₁, R x = R x' → V x = V x' := by
    intro x _ x' _ h
    obtain ⟨h1, h2⟩ := hRupd x x' h
    simp only [V]
    congr 1
    funext i
    by_cases hi : i = j
    · subst hi; exact h2
    · rw [h1, Function.update_of_ne hi]
  have hW : ∀ x ∈ Q₁, ∀ x' ∈ Q₁, R x = R x' → W x = W x' → x = x' := by
    intro x hx x' _ h hw
    obtain ⟨h1, _⟩ := hRupd x x' h
    have hd : x (pa j) + x (pb j) ≠ 0 := (mem_filter.1 hx).2
    have e := ext1_update x j (x' j)
    rw [← h1] at e
    have : (x' j - x j) * (x (pa j) + x (pb j)) = 0 := by
      have := congrArg Prod.fst hw
      simp only [W] at this
      rw [e] at this
      linear_combination -this
    have hxj : x' j = x j := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hd)
    rw [h1, hxj, Function.update_eq_self]
  have hcls : ∀ x ∈ Q₁, T ≤ #(Q₁.filter fun x' => R x' = R x) := by
    intro x hx
    have hxQ := (mem_filter.1 hx).1
    have hxt : x j ∈ t j := Fintype.mem_piFinset.1 hxQ j
    refine (hfib (x j) hxt).trans (card_le_card_of_injOn (fun s => Function.update x j s) ?_ ?_)
    · intro s hs
      simp only [Q₁, coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter] at hs ⊢
      refine ⟨⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩, ?_⟩
      · by_cases hi : i = j
        · subst hi; simpa using hs.1
        · rw [Function.update_of_ne hi]; exact Fintype.mem_piFinset.1 hxQ i
      · rw [Function.update_of_ne (pa_ne j), Function.update_of_ne (pb_ne j)]
        exact (mem_filter.1 hx).2
      · simp only [R, Function.update_idem, Function.update_self, Prod.mk.injEq, true_and]
        exact hs.2
    · intro s _ s' _ h
      simpa using congrFun h j
  have h1 := heavy_L2 Q₁ R W V T hT hV hW hcls
  have hQ1 : (#Q₁ : ℝ) ≤ #Q := by exact_mod_cast card_le_card (filter_subset _ _)
  have hn : (0 : ℝ) ≤ (n : ℝ) / Real.sqrt #S9 := by positivity
  calc biasS n S9 ψ (cntW Q W V)
      ≤ biasS n S9 ψ (cntW Q₁ W V) + biasS n S9 ψ (cntW Q₀ W V) := hb
    _ ≤ (n : ℝ) / Real.sqrt #S9 * (#Q / Real.sqrt T) + #Q₀ := by
        refine add_le_add ((biasS_le_L2 S9 hS9 ψ hψ _).trans
          (mul_le_mul_of_nonneg_left (h1.trans ?_) hn)) h0
        exact div_le_div_of_nonneg_right hQ1 (Real.sqrt_nonneg _)

end Heavy

section Light

variable {n : ℕ+} [Fact (n : ℕ).Prime]

/-- The vector `(w, v) ∈ F_p⁴`. -/
def vec4 (w v : ZMod n × ZMod n) : R4 n := ![w.1, w.2, v.1, v.2]

lemma sum_vec4 (h : R4 n → ℝ) : ∑ v, ∑ w, h (vec4 w v) = ∑ z, h z := by
  let e : (ZMod n × ZMod n) × (ZMod n × ZMod n) ≃ R4 n :=
    { toFun := fun q => vec4 q.1 q.2
      invFun := fun z => ((z 0, z 1), (z 2, z 3))
      left_inv := fun q => by simp [vec4]
      right_inv := fun z => by
        funext i; fin_cases i <;> rfl }
  rw [sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The product of the four encodings is `(ext₁ x, ext₁ (f x))`. -/
lemma prod_Φ_eq (f : Fin 8 → ZMod n → ZMod n) (x : Fin 8 → ZMod n) :
    Φ (f 0) (f 1) (x 0, x 1) * Φ (f 2) (f 3) (x 2, x 3) +
        Φ (f 4) (f 5) (x 4, x 5) * Φ (f 6) (f 7) (x 6, x 7) =
      vec4 (ext1 n x) (ext1 n fun i => f i (x i)) := by
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    simp [vec4, ext1, enc, Pi.add_apply, Pi.mul_apply]

/-- The eight sources as four pairs. -/
lemma sum_piFinset_eight (S : Fin 8 → Finset (ZMod n)) (g : (Fin 8 → ZMod n) → ℝ) :
    ∑ x ∈ Fintype.piFinset S, g x =
      ∑ y₁ ∈ S 0 ×ˢ S 1, ∑ y₂ ∈ S 2 ×ˢ S 3, ∑ y₃ ∈ S 4 ×ˢ S 5, ∑ y₄ ∈ S 6 ×ˢ S 7,
        g ![y₁.1, y₁.2, y₂.1, y₂.2, y₃.1, y₃.2, y₄.1, y₄.2] := by
  trans ∑ q ∈ (S 0 ×ˢ S 1) ×ˢ ((S 2 ×ˢ S 3) ×ˢ ((S 4 ×ˢ S 5) ×ˢ (S 6 ×ˢ S 7))),
      g ![q.1.1, q.1.2, q.2.1.1, q.2.1.2, q.2.2.1.1, q.2.2.1.2, q.2.2.2.1, q.2.2.2.2]
  swap
  · simp only [sum_product]
  refine sum_nbij' (fun x => ((x 0, x 1), (x 2, x 3), (x 4, x 5), (x 6, x 7)))
    (fun q => ![q.1.1, q.1.2, q.2.1.1, q.2.1.2, q.2.2.1.1, q.2.2.1.2, q.2.2.2.1, q.2.2.2.2])
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_coe, Fintype.mem_piFinset] at hx
    simp [hx]
  · intro q hq
    simp only [mem_coe, mem_product] at hq
    simp only [mem_coe, Fintype.mem_piFinset]
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      simp [hq]
  · intro x _
    funext i; fin_cases i <;> rfl
  · intro q _; rfl
  · intro x _; congr 1; funext i; fin_cases i <;> rfl

/-- **Case (a) of the thesis**: all eight sources light, through Theorem 11.2.19. -/
lemma light_piece (hp : 5 ≤ (n : ℕ)) (S9 : Finset (ZMod n × ZMod n)) (hS9 : S9.Nonempty)
    (ψ : AddChar (ZMod n) ℂ) (hψ : ψ ≠ 0) (S : Fin 8 → Finset (ZMod n))
    (f : Fin 8 → ZMod n → ZMod n) (T : ℕ) (hT : 1 ≤ T)
    (hTf : ∀ i s, #((S i).filter fun y => f i y = s) ≤ T) (hfix : ∀ x ∈ S 0, f 0 x ≠ x)
    (Λ l : ℝ) (hΛ : 1 ≤ Λ) (hl : 2 ^ 47 ≤ l) (hlΛ : 2 * Λ ^ 3 ≤ l)
    (hS : ∀ i, (n : ℝ) / Λ ≤ #(S i)) (hunit : 20 * (n : ℝ) * T * Λ ^ 3 ≤ P2 n)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (hN₀p : (n : ℕ) ≤ N₀ ^ 2)
    (hsize : 2 * l ^ 1357 * (4 * T ^ 2 * (n * N₀) + n * (T + 17) : ℕ) ≤ P2 n / l ^ 183)
    (hbig : spBound (l ^ 1357) * P2 n < (n : ℝ) ^ 3) :
    biasS n S9 ψ (cntW (Fintype.piFinset S) (ext1 n) (fun x => ext1 n fun i => f i (x i))) ≤
      ((n : ℝ) / Real.sqrt #S9 * (1 / l ^ 6) + (30 * T * Λ ^ 2 / n + 12 / Λ + 1 / l)) *
        #(Fintype.piFinset S) := by
  obtain ⟨g, b, hg0, hb0, hcnt, hbsum, hgsq⟩ :=
    theorem_11_2_19 hp S f T hT hTf hfix Λ l hΛ hl hlΛ hS hunit N₀ hN₀ hN₀p hsize hbig
  set W := ext1 n
  set V : (Fin 8 → ZMod n) → ZMod n × ZMod n := fun x => ext1 n fun i => f i (x i)
  set N : ℝ := (#(Fintype.piFinset S) : ℝ)
  have hN : N = #(S 0 ×ˢ S 1) * #(S 2 ×ˢ S 3) * #(S 4 ×ˢ S 5) * #(S 6 ×ˢ S 7) := by
    simp only [N, Fintype.card_piFinset, card_product, Fin.prod_univ_eight]; push_cast; ring
  have vec4_inj : ∀ a b c d : ZMod n × ZMod n, vec4 a b = vec4 c d ↔ a = c ∧ b = d := by
    intro a b c d
    constructor
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1
      have h2 := congrFun h 2; have h3 := congrFun h 3
      simp [vec4] at h0 h1 h2 h3
      exact ⟨Prod.ext h0 h1, Prod.ext h2 h3⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hc : ∀ w v, cntW (Fintype.piFinset S) W V w v = g (vec4 w v) + b (vec4 w v) := by
    intro w v
    have key : ∀ x : Fin 8 → ZMod n, (Φ (f 0) (f 1) (x 0, x 1) * Φ (f 2) (f 3) (x 2, x 3) +
        Φ (f 4) (f 5) (x 4, x 5) * Φ (f 6) (f 7) (x 6, x 7) = vec4 w v) ↔ (W x = w ∧ V x = v) :=
      fun x => by rw [prod_Φ_eq, vec4_inj]
    rw [← hcnt (vec4 w v)]
    simp only [cntW]
    rw [card_filter, Nat.cast_sum, sum_piFinset_eight]
    refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => sum_congr rfl fun y₃ _ =>
      sum_congr rfl fun y₄ _ => ?_
    have hk := key ![y₁.1, y₁.2, y₂.1, y₂.2, y₃.1, y₃.2, y₄.1, y₄.2]
    have e : ∀ i : Fin 8, ![y₁.1, y₁.2, y₂.1, y₂.2, y₃.1, y₃.2, y₄.1, y₄.2] i =
        ![y₁.1, y₁.2, y₂.1, y₂.2, y₃.1, y₃.2, y₄.1, y₄.2] i := fun _ => rfl
    change ((if _ then 1 else 0 : ℕ) : ℝ) = ind _
    unfold ind
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (hk.2 h1) h2
    · exact absurd (hk.1 h2) h1
    · simp
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hl0 : 0 < l := by linarith
  have hb1 : biasS n S9 ψ (fun w v => b (vec4 w v)) ≤ (30 * T * Λ ^ 2 / n + 12 / Λ + 1 / l) * N := by
    refine (biasS_le_L1 S9 ψ _).trans ?_
    simp_rw [abs_of_nonneg (hb0 _)]
    rw [sum_vec4 b, hN]; exact hbsum
  have hg1 : biasS n S9 ψ (fun w v => g (vec4 w v)) ≤ (n : ℝ) / Real.sqrt #S9 * (1 / l ^ 6) * N := by
    refine (biasS_le_L2 S9 hS9 ψ hψ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Cauchy-Schwarz over `v`
    set a : ZMod n × ZMod n → ℝ := fun v => ∑ w, g (vec4 w v) ^ 2
    have ha : ∀ v, 0 ≤ a v := fun v => sum_nonneg fun _ _ => sq_nonneg _
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun v => Real.sqrt (a v))
    simp only [one_pow, sum_const, card_univ, Fintype.card_prod, ZMod.card, one_mul,
      Real.sq_sqrt (ha _), nsmul_eq_mul, mul_one] at cs
    have hsa : ∑ v, a v = ∑ z, g z ^ 2 := sum_vec4 (fun z => g z ^ 2)
    rw [hsa] at cs
    have hg2 : ∑ z, g z ^ 2 ≤ (N / (n * l ^ 6)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity), hN]
      have : (n : ℝ) ^ 2 = P2 n := rfl
      calc (∑ z, g z ^ 2) * ((n : ℝ) * l ^ 6) ^ 2 = (∑ z, g z ^ 2) * (P2 n * l ^ 12) := by
            rw [← this]; ring
        _ ≤ _ := hgsq
    have h1 : (∑ v, Real.sqrt (a v)) ^ 2 ≤ ((n : ℝ) * (N / (n * l ^ 6))) ^ 2 := by
      calc (∑ v, Real.sqrt (a v)) ^ 2 ≤ ((n : ℝ) * n) * ∑ z, g z ^ 2 := by
            push_cast at cs ⊢; linarith
        _ ≤ ((n : ℝ) * n) * (N / (n * l ^ 6)) ^ 2 := mul_le_mul_of_nonneg_left hg2 (by positivity)
        _ = _ := by ring
    have h2 := (pow_le_pow_iff_left₀ (sum_nonneg fun v _ => Real.sqrt_nonneg _)
      (by positivity) two_ne_zero).1 h1
    calc ∑ v, Real.sqrt (a v) ≤ (n : ℝ) * (N / (n * l ^ 6)) := h2
      _ = 1 / l ^ 6 * N := by field_simp
  have hsplit := biasS_add S9 ψ (fun w v => g (vec4 w v)) (fun w v => b (vec4 w v))
  have : (fun w v => g (vec4 w v) + b (vec4 w v)) = cntW (Fintype.piFinset S) W V := by
    funext w v; rw [hc]
  rw [this] at hsplit
  calc _ ≤ _ := hsplit
    _ ≤ (n : ℝ) / Real.sqrt #S9 * (1 / l ^ 6) * N + (30 * T * Λ ^ 2 / n + 12 / Λ + 1 / l) * N :=
        add_le_add hg1 hb1
    _ = _ := by ring

end Light

section Partition

variable {n : ℕ+} [Fact (n : ℕ).Prime]

/-- The light part of `S`: the elements whose fiber under `g` in `S` has at most `T` elements. -/
def lightPart (S : Finset (ZMod n)) (g : ZMod n → ZMod n) (T : ℕ) : Finset (ZMod n) :=
  S.filter fun s => #(S.filter fun s' => g s' = g s) ≤ T

/-- The heavy part of `S`. -/
def heavyPart (S : Finset (ZMod n)) (g : ZMod n → ZMod n) (T : ℕ) : Finset (ZMod n) :=
  S.filter fun s => ¬ #(S.filter fun s' => g s' = g s) ≤ T

/-- The part `b` (`true` = heavy) of `S`. -/
def part (S : Finset (ZMod n)) (g : ZMod n → ZMod n) (T : ℕ) (b : Bool) : Finset (ZMod n) :=
  if b then heavyPart S g T else lightPart S g T

lemma part_subset (S : Finset (ZMod n)) (g : ZMod n → ZMod n) (T : ℕ) (b : Bool) :
    part S g T b ⊆ S := by
  unfold part lightPart heavyPart; split_ifs <;> exact filter_subset _ _

lemma lightPart_fiber (S : Finset (ZMod n)) (g : ZMod n → ZMod n) (T : ℕ) (s : ZMod n) :
    #((lightPart S g T).filter fun y => g y = s) ≤ T := by
  rcases ((lightPart S g T).filter fun y => g y = s).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h]; simp
  simp only [lightPart, mem_filter] at hy
  refine le_trans (card_le_card fun x hx => ?_) hy.1.2
  simp only [lightPart, mem_filter] at hx ⊢
  exact ⟨hx.1.1, hx.2.trans hy.2.symm⟩

lemma heavyPart_fiber (S : Finset (ZMod n)) (g : ZMod n → ZMod n) (T : ℕ) :
    ∀ s ∈ heavyPart S g T, T + 1 ≤ #((heavyPart S g T).filter fun s' => g s' = g s) := by
  intro s hs
  simp only [heavyPart, mem_filter, not_le] at hs
  refine le_trans hs.2 (card_le_card fun x hx => ?_)
  simp only [heavyPart, mem_filter, not_le] at hx ⊢
  refine ⟨⟨hx.1, ?_⟩, hx.2⟩
  have : (S.filter fun s' => g s' = g x) = S.filter fun s' => g s' = g s := by
    rw [hx.2]
  rw [this]; exact hs.2

/-- The pieces `Π_i part_i(I i)` partition `Π S`, so the counts add up. -/
lemma cntW_partition (S : Fin 8 → Finset (ZMod n)) (f : Fin 8 → ZMod n → ZMod n) (T : ℕ)
    (W V : (Fin 8 → ZMod n) → ZMod n × ZMod n) (w v : ZMod n × ZMod n) :
    cntW (Fintype.piFinset S) W V w v =
      ∑ I : Fin 8 → Bool, cntW (Fintype.piFinset fun i => part (S i) (f i) T (I i)) W V w v := by
  simp only [cntW]
  rw [← Nat.cast_sum, ← card_biUnion]
  · congr 2
    ext x
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨fun i => decide (¬ #((S i).filter fun s' => f i s' = f i (x i)) ≤ T), fun i => ?_, h⟩
      by_cases hi : #((S i).filter fun s' => f i s' = f i (x i)) ≤ T
      · simp only [hi, not_true_eq_false, decide_false, part, Bool.false_eq_true, if_false,
          lightPart, mem_filter]
        exact ⟨hx i, trivial⟩
      · simp only [hi, not_false_eq_true, decide_true, part, if_true, heavyPart, mem_filter]
        exact ⟨hx i, trivial⟩
    · rintro ⟨I, hI, h⟩
      exact ⟨fun i => part_subset _ _ _ _ (hI i), h⟩
  · intro I _ J _ hIJ
    refine disjoint_filter_filter ?_
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    apply hIJ
    funext i
    have h1 := Fintype.mem_piFinset.1 hxI i
    have h2 := Fintype.mem_piFinset.1 hxJ i
    cases hI : I i <;> cases hJ : J i <;> simp only [hI, hJ, part, if_true, if_false,
      Bool.false_eq_true, lightPart, heavyPart, mem_filter] at h1 h2 <;> first
      | rfl | exact absurd h1.2 h2.2 | exact absurd h2.2 h1.2

lemma card_piFinset_part_le (S : Fin 8 → Finset (ZMod n)) (f : Fin 8 → ZMod n → ZMod n) (T : ℕ)
    (I : Fin 8 → Bool) :
    #(Fintype.piFinset fun i => part (S i) (f i) T (I i)) ≤ #(Fintype.piFinset S) :=
  card_le_card fun x hx => Fintype.mem_piFinset.2 fun i =>
    part_subset _ _ _ _ (Fintype.mem_piFinset.1 hx i)

lemma sum_card_pieces (S : Fin 8 → Finset (ZMod n)) (f : Fin 8 → ZMod n → ZMod n) (T : ℕ) :
    ∑ I : Fin 8 → Bool, (#(Fintype.piFinset fun i => part (S i) (f i) T (I i)) : ℝ) =
      #(Fintype.piFinset S) := by
  have h := fun w v => cntW_partition S f T (ext1 n) (ext1 n) w v
  set Q : (Fin 8 → Bool) → Finset (Fin 8 → ZMod n) :=
    fun I => Fintype.piFinset fun i => part (S i) (f i) T (I i)
  calc ∑ I, (#(Q I) : ℝ) = ∑ I, ∑ v, ∑ w, cntW (Q I) (ext1 n) (ext1 n) w v :=
        sum_congr rfl fun I _ => (sum_cntW _ _ _).symm
    _ = ∑ v, ∑ w, ∑ I, cntW (Q I) (ext1 n) (ext1 n) w v := by
        rw [sum_comm]; exact sum_congr rfl fun v _ => sum_comm
    _ = ∑ v, ∑ w, cntW (Fintype.piFinset S) (ext1 n) (ext1 n) w v :=
        sum_congr rfl fun v _ => sum_congr rfl fun w _ => (h w v).symm
    _ = _ := sum_cntW _ _ _

/-- A product with one smaller factor: `|Π t| · |S i| ≤ |t i| · |Π S|` when `t ≤ S`. -/
lemma card_piFinset_mul_le (S t : Fin 8 → Finset (ZMod n)) (ht : ∀ k, t k ⊆ S k) (i : Fin 8) :
    #(Fintype.piFinset t) * #(S i) ≤ #(t i) * #(Fintype.piFinset S) := by
  simp only [Fintype.card_piFinset]
  rw [← mul_prod_erase univ (fun k => #(t k)) (mem_univ i),
    ← mul_prod_erase univ (fun k => #(S k)) (mem_univ i)]
  have : ∏ k ∈ univ.erase i, #(t k) ≤ ∏ k ∈ univ.erase i, #(S k) :=
    prod_le_prod' fun k _ => card_le_card (ht k)
  calc #(t i) * (∏ k ∈ univ.erase i, #(t k)) * #(S i)
      ≤ #(t i) * (∏ k ∈ univ.erase i, #(S k)) * #(S i) := by gcongr
    _ = #(t i) * (#(S i) * ∏ k ∈ univ.erase i, #(S k)) := by ring

end Partition

section Total

variable {n : ℕ+} [Fact (n : ℕ).Prime]

/-- The total bias of `(ext₁ X, ext₁ f(X))` for `X` uniform on `Π S`, unnormalised. -/
lemma bias_total (hp : 5 ≤ (n : ℕ)) (S9 : Finset (ZMod n × ZMod n)) (hS9 : S9.Nonempty)
    (ψ : AddChar (ZMod n) ℂ) (hψ : ψ ≠ 0) (S : Fin 8 → Finset (ZMod n))
    (f : Fin 8 → ZMod n → ZMod n) (hfix : ∀ x ∈ S 0, f 0 x ≠ x) (T : ℕ) (hT : 1 ≤ T)
    (Λ l : ℝ) (hΛ : 1 ≤ Λ) (hl : 2 ^ 47 ≤ l) (hlΛ : 2 * Λ ^ 3 ≤ l)
    (hunit : 20 * (n : ℝ) * T * Λ ^ 3 ≤ P2 n)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (hN₀p : (n : ℕ) ≤ N₀ ^ 2)
    (hsize : 2 * l ^ 1357 * (4 * T ^ 2 * (n * N₀) + n * (T + 17) : ℕ) ≤ P2 n / l ^ 183)
    (hbig : spBound (l ^ 1357) * P2 n < (n : ℝ) ^ 3)
    (σ : ℝ) (hσ : 0 < σ) (hSσ : ∀ i, σ ≤ #(S i)) :
    biasS n S9 ψ (cntW (Fintype.piFinset S) (ext1 n) (fun x => ext1 n fun i => f i (x i))) ≤
      ((n : ℝ) / Real.sqrt #S9 * (1 / l ^ 6 + 1 / Real.sqrt (T + 1)) +
        (30 * T * Λ ^ 2 / n + 12 / Λ + 1 / l) + (n : ℝ) / Λ / σ + 256 / σ) *
        #(Fintype.piFinset S) := by
  set W := ext1 n
  set V : (Fin 8 → ZMod n) → ZMod n × ZMod n := fun x => ext1 n fun i => f i (x i)
  set P := Fintype.piFinset S
  set Q : (Fin 8 → Bool) → Finset (Fin 8 → ZMod n) :=
    fun I => Fintype.piFinset fun i => part (S i) (f i) T (I i)
  set I₀ : Fin 8 → Bool := fun _ => false
  set c := (n : ℝ) / Real.sqrt #S9
  set β := 30 * T * Λ ^ 2 / n + 12 / Λ + 1 / l
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hl0 : 0 < l := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hc0 : 0 ≤ c := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hP0 : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  -- split into the pieces
  have h1 : biasS n S9 ψ (cntW P W V) ≤ ∑ I, biasS n S9 ψ (cntW (Q I) W V) := by
    have := biasS_sum S9 ψ univ (fun I => cntW (Q I) W V)
    have e : (fun w v => ∑ I ∈ univ, cntW (Q I) W V w v) = cntW P W V := by
      funext w v; exact (cntW_partition S f T W V w v).symm
    rwa [e] at this
  rw [← add_sum_erase univ _ (mem_univ I₀)] at h1
  -- the all-light piece
  have hQ0 : biasS n S9 ψ (cntW (Q I₀) W V) ≤ (c * (1 / l ^ 6) + β + (n : ℝ) / Λ / σ) * #P := by
    have hQP : (#(Q I₀) : ℝ) ≤ #P := by exact_mod_cast card_piFinset_part_le S f T I₀
    by_cases hall : ∀ i, (n : ℝ) / Λ ≤ #(part (S i) (f i) T false)
    · have h := light_piece hp S9 hS9 ψ hψ (fun i => part (S i) (f i) T false) f T hT
        (fun i s => lightPart_fiber (S i) (f i) T s)
        (fun x hx => hfix x (part_subset _ _ _ _ hx)) Λ l hΛ hl hlΛ hall hunit N₀ hN₀ hN₀p
        hsize hbig
      refine h.trans ?_
      have hx : (0 : ℝ) ≤ n / Λ / σ := by positivity
      calc (c * (1 / l ^ 6) + β) * #(Q I₀) ≤ (c * (1 / l ^ 6) + β) * #P :=
            mul_le_mul_of_nonneg_left hQP (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hP0
    · push_neg at hall
      obtain ⟨i, hi⟩ := hall
      refine (biasS_le_L1 S9 ψ _).trans ?_
      have : ∀ v w, |cntW (Q I₀) W V w v| = cntW (Q I₀) W V w v := fun _ _ =>
        abs_of_nonneg (Nat.cast_nonneg _)
      simp_rw [this]
      rw [sum_cntW]
      have hm := card_piFinset_mul_le S (fun i => part (S i) (f i) T false)
        (fun k => part_subset _ _ _ _) i
      have hm' : (#(Q I₀) : ℝ) * #(S i) ≤ #(part (S i) (f i) T false) * #P := by exact_mod_cast hm
      have hSi : σ ≤ #(S i) := hSσ i
      have : (#(Q I₀) : ℝ) ≤ (n : ℝ) / Λ / σ * #P := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
        calc (#(Q I₀) : ℝ) * σ ≤ #(Q I₀) * #(S i) :=
              mul_le_mul_of_nonneg_left hSi (Nat.cast_nonneg _)
          _ ≤ #(part (S i) (f i) T false) * #P := hm'
          _ ≤ (n : ℝ) / Λ * #P := mul_le_mul_of_nonneg_right hi.le hP0
      refine this.trans (mul_le_mul_of_nonneg_right ?_ hP0)
      have : 0 ≤ c * (1 / l ^ 6) + β := by positivity
      linarith
  -- the pieces with a heavy factor
  have hQI : ∀ I ∈ univ.erase I₀, biasS n S9 ψ (cntW (Q I) W V) ≤
      c * (#(Q I) / Real.sqrt (T + 1 : ℕ)) + #P / σ := by
    intro I hI
    obtain ⟨j, hj⟩ : ∃ j, I j = true := by
      by_contra h
      push_neg at h
      exact (mem_erase.1 hI).1 (funext fun i => by simpa using h i)
    have hfib : ∀ s ∈ part (S j) (f j) T (I j),
        T + 1 ≤ #((part (S j) (f j) T (I j)).filter fun s' => f j s' = f j s) := by
      rw [hj]; exact heavyPart_fiber (S j) (f j) T
    have h := heavy_piece S9 hS9 ψ hψ f (fun i => part (S i) (f i) T (I i)) j (T + 1)
      (Nat.succ_pos _) hfib
    refine h.trans (add_le_add le_rfl ?_)
    have hdeg := card_deg_mul_le S (pa j) (pb j) (pa_ne_pb j)
    have hsub : #((Q I).filter fun x => x (pa j) + x (pb j) = 0) ≤
        #(P.filter fun x => x (pa j) + x (pb j) = 0) :=
      card_le_card (filter_subset_filter _ fun x hx => Fintype.mem_piFinset.2 fun i =>
        part_subset _ _ _ _ (Fintype.mem_piFinset.1 hx i))
    have hdeg' : (#(P.filter fun x => x (pa j) + x (pb j) = 0) : ℝ) * #(S (pa j)) ≤ #P := by
      exact_mod_cast hdeg
    rw [le_div_iff₀ hσ]
    calc (#((Q I).filter fun x => x (pa j) + x (pb j) = 0) : ℝ) * σ
        ≤ #(P.filter fun x => x (pa j) + x (pb j) = 0) * #(S (pa j)) := by
          refine mul_le_mul (by exact_mod_cast hsub) (hSσ _) hσ.le (Nat.cast_nonneg _)
      _ ≤ #P := hdeg'
  have hsumQ : ∑ I ∈ univ.erase I₀, (#(Q I) : ℝ) ≤ #P := by
    rw [← sum_card_pieces S f T]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have hcard : (#(univ.erase I₀) : ℝ) ≤ 256 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]; norm_num
  have hrest : ∑ I ∈ univ.erase I₀, biasS n S9 ψ (cntW (Q I) W V) ≤
      c * (1 / Real.sqrt (T + 1)) * #P + 256 / σ * #P := by
    refine (sum_le_sum hQI).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, nsmul_eq_mul]
    have hs : (0 : ℝ) < Real.sqrt (T + 1 : ℕ) := Real.sqrt_pos.2 (by positivity)
    push_cast at hs ⊢
    refine add_le_add ?_ ?_
    · rw [mul_assoc, one_div_mul_eq_div]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsumQ hs.le) hc0
    · rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
  calc biasS n S9 ψ (cntW P W V) ≤ _ := h1
    _ ≤ (c * (1 / l ^ 6) + β + (n : ℝ) / Λ / σ) * #P +
          (c * (1 / Real.sqrt (T + 1)) * #P + 256 / σ * #P) := add_le_add hQ0 hrest
    _ = _ := by ring

end Total

section Main

variable (n M : ℕ+) [Fact (n : ℕ).Prime]

/-- **Theorem 11.2.20** of [Chattopadhyay's thesis], for flat sources and with explicit
parameters. `X = (X₁, …, X₈)` is uniform on `Π S` and `Y` uniform on `S9`, independently;
`f₁` has no fixed point on `S 0`, the other tampering functions are arbitrary. The left side is
`SD((nmExt(X, Y), nmExt(f(X), f₉(Y))) ; (U_M, nmExt(f(X), f₉(Y))))`. The parameters `T, Λ, l, N₀`
are those of Theorem 11.2.19, `σ` is a lower bound on the sizes of the `S i`. -/
theorem theorem_11_2_20_core (hp : 5 ≤ (n : ℕ)) (S : Fin 8 → Finset (ZMod n))
    (S9 : Finset (ZMod n × ZMod n)) (hS9 : S9.Nonempty) (f : Fin 8 → ZMod n → ZMod n)
    (f9 : ZMod n × ZMod n → ZMod n × ZMod n) (hfix : ∀ x ∈ S 0, f 0 x ≠ x)
    (T : ℕ) (hT : 1 ≤ T) (Λ l : ℝ) (hΛ : 1 ≤ Λ) (hl : 2 ^ 47 ≤ l) (hlΛ : 2 * Λ ^ 3 ≤ l)
    (hunit : 20 * (n : ℝ) * T * Λ ^ 3 ≤ P2 n)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (hN₀p : (n : ℕ) ≤ N₀ ^ 2)
    (hsize : 2 * l ^ 1357 * (4 * T ^ 2 * (n * N₀) + n * (T + 17) : ℕ) ≤ P2 n / l ^ 183)
    (hbig : spBound (l ^ 1357) * P2 n < (n : ℝ) ^ 3)
    (σ : ℝ) (hσ : 0 < σ) (hSσ : ∀ i, σ ≤ #(S i)) :
    (1 / 2 : ℝ) * ∑ z : ZMod M, ∑ z' : ZMod M,
      |(∑ x ∈ Fintype.piFinset S, ∑ y ∈ S9,
          if nmExt n M x y = z ∧ nmExt n M (fun i => f i (x i)) (f9 y) = z' then
            1 / ((#(Fintype.piFinset S) : ℝ) * #S9) else 0) -
        1 / (M : ℝ) * ∑ x ∈ Fintype.piFinset S, ∑ y ∈ S9,
          if nmExt n M (fun i => f i (x i)) (f9 y) = z' then
            1 / ((#(Fintype.piFinset S) : ℝ) * #S9) else 0| ≤
      (1 / 2 : ℝ) * (M * (6 * Real.log n + 6) *
        ((n : ℝ) / Real.sqrt #S9 * (1 / l ^ 6 + 1 / Real.sqrt (T + 1)) +
          (30 * T * Λ ^ 2 / n + 12 / Λ + 1 / l) + (n : ℝ) / Λ / σ + 256 / σ) +
        (M : ℝ) / n) := by
  set P := Fintype.piFinset S
  set W := ext1 n
  set V : (Fin 8 → ZMod n) → ZMod n × ZMod n := fun x => ext1 n fun i => f i (x i)
  set ε := (n : ℝ) / Real.sqrt #S9 * (1 / l ^ 6 + 1 / Real.sqrt (T + 1)) +
    (30 * T * Λ ^ 2 / n + 12 / Λ + 1 / l) + (n : ℝ) / Λ / σ + 256 / σ
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hl0 : 0 < l := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hε0 : 0 ≤ ε := by positivity
  have hPne : P.Nonempty := by
    refine Fintype.piFinset_nonempty.2 fun i => card_pos.1 ?_
    exact_mod_cast hσ.trans_le (hSσ i)
  have hP : (0 : ℝ) < #P := by exact_mod_cast hPne.card_pos
  have hS0 : (0 : ℝ) < #S9 := by exact_mod_cast hS9.card_pos
  set c : (Fin 8 → ZMod n) → ℝ := fun x => if x ∈ P then 1 / (#P : ℝ) else 0
  -- the uniform weight on `P`
  have hconv : ∀ A : (Fin 8 → ZMod n) → ZMod n × ZMod n → Prop,
      [∀ x y, Decidable (A x y)] →
      ∑ x ∈ P, ∑ y ∈ S9, (if A x y then 1 / ((#P : ℝ) * #S9) else 0) =
        ∑ x, ∑ y ∈ S9, if A x y then c x / #S9 else 0 := by
    intro A _
    rw [← sum_subset (subset_univ P)]
    · refine sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
      simp only [c, hx, if_true]; split_ifs <;> field_simp
    · intro x _ hx
      refine sum_eq_zero fun y _ => ?_
      simp [c, hx]
  have hjoint : ∀ w v, jointW n c W V w v = (1 / (#P : ℝ)) * cntW P W V w v := by
    intro w v
    simp only [jointW, cntW, c]
    rw [card_filter, Nat.cast_sum, mul_sum, ← sum_subset (subset_univ P)]
    · refine sum_congr rfl fun x hx => ?_
      simp only [hx, if_true]; split_ifs <;> simp
    · intro x _ hx; simp [hx]
  have hμsum : ∑ v, ∑ w, jointW n c W V w v = 1 := by
    simp_rw [hjoint, ← mul_sum, sum_cntW]
    field_simp
  have hbias : ∀ ψ : AddChar (ZMod n) ℂ, ψ ≠ 0 →
      ∑ v, ∑ y ∈ S9, (1 / (#S9 : ℝ)) * ‖∑ w, (jointW n c W V w v : ℂ) * ψ (IP w y)‖ ≤ ε := by
    intro ψ hψ
    have e : (fun w v => jointW n c W V w v) = fun w v => (1 / (#P : ℝ)) * cntW P W V w v := by
      funext w v; exact hjoint w v
    change biasS n S9 ψ (fun w v => jointW n c W V w v) ≤ ε
    rw [e, biasS_smul S9 ψ _ (by positivity)]
    have h := bias_total hp S9 hS9 ψ hψ S f hfix T hT Λ l hΛ hl hlΛ hunit N₀ hN₀ hN₀p hsize hbig
      σ hσ hSσ
    rw [one_div_mul_eq_div, div_le_iff₀ hP]
    exact h
  have hdev := ip_dev n M (jointW n c W V)
    (fun w v => sum_nonneg fun x _ => by
      simp only [c]; split_ifs <;> positivity) S9 hS9 ε hε0 hbias
  rw [hμsum, one_mul] at hdev
  have hred := sd_reduction n M c W V S9 f9
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hred.trans hdev)) (by norm_num)
  refine sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
  rw [hconv (fun x y => nmExt n M x y = z ∧ nmExt n M (fun i => f i (x i)) (f9 y) = z'),
    hconv (fun x y => nmExt n M (fun i => f i (x i)) (f9 y) = z')]
  rfl

end Main

end NMExt
