/-
# Steps 3-5 of the proof of Theorem C.28(i)

Here the value `ā` of the advice part `A` is fixed and good. `X, Y` are the sources given `A = ā`;
`x3, x3'` are the third blocks of `X, X' = g(X)`, `y3, y3', y4, y4'` the third and fourth blocks of
`Y, Y' = h(Y)`, and `α ≠ α'` are the two advice strings.
-/
import CnmcLean.Explicit.Cited
import CnmcLean.Explicit.CondEntropy

open Finset

namespace Cnmc

namespace Explicit

variable {Q B3 B4 A V R O : Type*} [Fintype Q] [Fintype B3] [DecidableEq B3]
  [Fintype B4] [DecidableEq B4] [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
  [Fintype O] [DecidableEq O]

/-- Sums over the prefix: every seed `r` has the same number of extensions `v`. -/
lemma sum_prefix [Nonempty R] (pre : V → R)
    (hpre : ∀ r, (univ.filter fun v => pre v = r).card * Fintype.card R = Fintype.card V)
    (F : R → ℝ) :
    ∑ v, F (pre v) = Fintype.card V / Fintype.card R * ∑ r, F r := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := pre)
    (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.1 hv).2], Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  rw [eq_div_iff hR.ne']
  exact_mod_cast hpre r

lemma sum4_swap {I1 I2 I3 I4 : Type*} [Fintype I1] [Fintype I2] [Fintype I3] [Fintype I4]
    (F : I1 → I2 → I3 → I4 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
  calc _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d := Finset.sum_congr rfl fun a _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **Step 3**, equation (20): given `A = ā`, the expectation of `2·SD(V; U)` over the values `c` of
`(Y₃, Y₃')` and `v'` of `V'` is at most `2ε_cb`. -/
lemma step3 {cb : B3 → B3 → A → V} {k3 εc : ℝ} (hcb : IsStrongCB cb k3 εc) (X Y : FinDist Q)
    (x3 x3' y3 y3' : Q → B3) (hx3 : ∀ b, mass X.prob x3 b ≤ 2 ^ (-k3))
    (hy3 : ∀ b, mass Y.prob y3 b ≤ 2 ^ (-k3)) {α α' : A} (hα : α ≠ α') :
    ∑ c : B3 × B3, mass Y.prob (fun y => (y3 y, y3' y)) c *
      ∑ v', mass X.prob (fun x => cb (x3' x) c.2 α') v' *
        ∑ v, |mass (condLaw X.prob (fun x => cb (x3' x) c.2 α') v') (fun x => cb (x3 x) c.1 α) v -
          1 / (Fintype.card V : ℝ)| ≤ 2 * εc := by
  have marg : ∀ (Z : FinDist Q) (f f' : Q → B3) (b : B3),
      ∑ b', (Z.law fun x => (f x, f' x)).prob (b, b') = mass Z.prob f b := by
    intro Z f f' b
    simp only [FinDist.law, mass]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : f x = b <;> simp [h]
  have h := hcb (X.law fun x => (x3 x, x3' x)) (Y.law fun y => (y3 y, y3' y))
    (fun b => (marg X x3 x3' b).trans_le (hx3 b)) (fun b => (marg Y y3 y3' b).trans_le (hy3 b))
    α α' hα
  refine le_trans (le_of_eq ?_) (by linarith :
    (∑ y : B3 × B3, ∑ v, ∑ v', |(∑ x : B3 × B3, if cb x.1 y.1 α = v ∧ cb x.2 y.2 α' = v' then
        (X.law fun x => (x3 x, x3' x)).prob x * (Y.law fun y => (y3 y, y3' y)).prob y else 0) -
      1 / (Fintype.card V : ℝ) * ∑ x : B3 × B3, if cb x.2 y.2 α' = v' then
        (X.law fun x => (x3 x, x3' x)).prob x * (Y.law fun y => (y3 y, y3' y)).prob y else 0|) ≤
      2 * εc)
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm (γ := V)]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  set T := (Y.law fun y => (y3 y, y3' y)).prob c with hT
  have hT0 : 0 ≤ T := (Y.law _).nonneg c
  -- both sums as probabilities for `X`
  have e1 : (∑ x : B3 × B3, if cb x.1 c.1 α = v ∧ cb x.2 c.2 α' = v' then
      (X.law fun x => (x3 x, x3' x)).prob x * T else 0) =
      T * (mass X.prob (fun x => cb (x3' x) c.2 α') v' *
        mass (condLaw X.prob (fun x => cb (x3' x) c.2 α') v') (fun x => cb (x3 x) c.1 α) v) := by
    have := sum_mass X.prob (fun x => (x3 x, x3' x))
      (fun x => if cb x.1 c.1 α = v ∧ cb x.2 c.2 α' = v' then T else 0)
    simp only [mul_ite, mul_zero] at this
    refine (this.trans ?_)
    simp only [mass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 := mass_mul_condLaw X.nonneg (fun x => cb (x3' x) c.2 α') v' x
    unfold mass at h2
    split_ifs with a1 a2 a2
    · rw [h2, ite_eq_left a1.2]; ring
    · exact absurd a1.1 a2
    · rw [h2, ite_eq_right fun a3 => a1 ⟨a2, a3⟩, mul_zero]
    · simp
  have e2 : (∑ x : B3 × B3, if cb x.2 c.2 α' = v' then
      (X.law fun x => (x3 x, x3' x)).prob x * T else 0) =
      T * mass X.prob (fun x => cb (x3' x) c.2 α') v' := by
    have := sum_mass X.prob (fun x => (x3 x, x3' x)) (fun x => if cb x.2 c.2 α' = v' then T else 0)
    simp only [mul_ite, mul_zero] at this
    refine (this.trans ?_)
    simp only [mass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  rw [e1, e2]
  set P := mass X.prob (fun x => cb (x3' x) c.2 α') v'
  have hP0 : 0 ≤ P := mass_nonneg X.nonneg _ _
  rw [show ∀ m : ℝ, T * (P * m) - 1 / (Fintype.card V : ℝ) * (T * P) =
    (T * P) * (m - 1 / (Fintype.card V : ℝ)) from fun m => by ring, abs_mul,
    abs_of_nonneg (mul_nonneg hT0 hP0), mul_assoc]
  rfl

/-- **Step 5**, for one value of `J`: the seed is `pre(V)` with `V = v(X)` independent of `Y₄`. If `Y₄`
has min-entropy at least `k4`, then `SD(W; U) ≤ SD(V; U) + ε_ie` (written without the factor
`1/2`). -/
lemma step5 [Nonempty R] [Nonempty V] {E : B4 → R → O} {pre : V → R} {k4 εe : ℝ}
    (hE : IsSeededExt E k4 εe)
    (hpre : ∀ r, (univ.filter fun v => pre v = r).card * Fintype.card R = Fintype.card V)
    (X Y : FinDist Q) (v : Q → V) (y4 : Q → B4) (hy4 : ∀ b, mass Y.prob y4 b ≤ 2 ^ (-k4)) :
    ∑ w, |∑ x, ∑ y, X.prob x * Y.prob y *
        ((if E (y4 y) (pre (v x)) = w then (1 : ℝ) else 0) - 1 / (Fintype.card O : ℝ))| ≤
      ∑ u, |mass X.prob v u - 1 / (Fintype.card V : ℝ)| + 2 * εe := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  -- the law of the output for a fixed seed
  set G : R → O → ℝ := fun r w => ∑ y, Y.prob y * (if E (y4 y) r = w then (1 : ℝ) else 0)
  have hG0 : ∀ r w, 0 ≤ G r w := fun r w => Finset.sum_nonneg fun y _ =>
    mul_nonneg (Y.nonneg y) (by split_ifs <;> norm_num)
  have hG1 : ∀ r, ∑ w, G r w = 1 := fun r => by
    simp only [G]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp [Y.sum_one]
  -- the triangle inequality through a uniform seed
  have hid : ∀ w, ∑ x, ∑ y, X.prob x * Y.prob y *
        ((if E (y4 y) (pre (v x)) = w then (1 : ℝ) else 0) - 1 / (Fintype.card O : ℝ)) =
      ∑ u, (mass X.prob v u - 1 / (Fintype.card V : ℝ)) * G (pre u) w +
        ∑ r, 1 / (Fintype.card R : ℝ) * (G r w - 1 / (Fintype.card O : ℝ)) := by
    intro w
    have h1 : ∀ x, ∑ y, X.prob x * Y.prob y *
        ((if E (y4 y) (pre (v x)) = w then (1 : ℝ) else 0) - 1 / (Fintype.card O : ℝ)) =
        X.prob x * (G (pre (v x)) w - 1 / (Fintype.card O : ℝ)) := by
      intro x
      simp only [G]
      simp_rw [mul_assoc, ← Finset.mul_sum, mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Y.sum_one, one_mul]
      ring
    simp_rw [h1]
    rw [← sum_mass X.prob v fun u => G (pre u) w - 1 / (Fintype.card O : ℝ)]
    have h2 := sum_prefix pre hpre fun r => G r w
    have h3 : ∑ u, mass X.prob v u = 1 := (X.law v).sum_one
    simp_rw [mul_sub, sub_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      h3, ← Finset.mul_sum, h2, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  -- a uniform seed gives an almost uniform output
  have hU : ∑ w, ∑ r, |1 / (Fintype.card R : ℝ) * (G r w - 1 / (Fintype.card O : ℝ))| ≤ 2 * εe := by
    have h := hE (Y.law y4) hy4
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) (by linarith :
      (∑ r : R, ∑ o : O, |(∑ x, if E x r = o then
        (Y.law y4).prob x * (1 / (Fintype.card R : ℝ)) else 0) -
          1 / (Fintype.card O : ℝ) * (1 / (Fintype.card R : ℝ))|) ≤ 2 * εe)
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun o _ => ?_
    congr 1
    have := sum_mass Y.prob y4 fun x => if E x r = o then (1 / (Fintype.card R : ℝ)) else 0
    simp only [mul_ite, mul_zero] at this
    rw [show (∑ x, if E x r = o then (Y.law y4).prob x * (1 / (Fintype.card R : ℝ)) else 0) = _
      from this]
    simp only [G]
    rw [mul_sub, Finset.mul_sum, mul_comm (1 / (Fintype.card O : ℝ))]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  simp_rw [hid]
  calc _ ≤ ∑ w, (∑ u, |mass X.prob v u - 1 / (Fintype.card V : ℝ)| * G (pre u) w +
          ∑ r, |1 / (Fintype.card R : ℝ) * (G r w - 1 / (Fintype.card O : ℝ))|) :=
        Finset.sum_le_sum fun w _ => (abs_add_le _ _).trans (add_le_add
          ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ => by
            rw [abs_mul, abs_of_nonneg (hG0 _ _)]))) (Finset.abs_sum_le_sum_abs _ _))
    _ = ∑ u, |mass X.prob v u - 1 / (Fintype.card V : ℝ)| +
          ∑ w, ∑ r, |1 / (Fintype.card R : ℝ) * (G r w - 1 / (Fintype.card O : ℝ))| := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hG1, mul_one]
    _ ≤ _ := by linarith

/-- The trivial bound `SD ≤ 1` for the output. -/
lemma output_trivial (X Y : FinDist Q) (F : Q → Q → O) :
    ∑ w, |∑ x, ∑ y, X.prob x * Y.prob y *
      ((if F x y = w then (1 : ℝ) else 0) - 1 / (Fintype.card O : ℝ))| ≤ 2 := by
  calc _ ≤ ∑ w, ∑ x, ∑ y, X.prob x * Y.prob y *
          |(if F x y = w then (1 : ℝ) else 0) - 1 / (Fintype.card O : ℝ)| := by
        refine Finset.sum_le_sum fun w _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)))
        rw [abs_mul, abs_of_nonneg (mul_nonneg (X.nonneg x) (Y.nonneg y))]
    _ = ∑ x, ∑ y, X.prob x * Y.prob y *
          ∑ w, |(if F x y = w then (1 : ℝ) else 0) - 1 / (Fintype.card O : ℝ)| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ x, ∑ y, X.prob x * Y.prob y * 2 := Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (sum_abs_dev _) (mul_nonneg (X.nonneg x) (Y.nonneg y))
    _ = 2 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, Y.sum_one, mul_one]
        rw [X.sum_one, one_mul]

/-- A bound for the conditional laws gives a bound for the expectation. -/
lemma mass_mul_le {p : Q → ℝ} (hp : ∀ x, 0 ≤ p x) {U : Type*} [DecidableEq U] (φ : Q → U) (u : U)
    {a b : ℝ} (h : 0 < mass p φ u → a ≤ b) : mass p φ u * a ≤ mass p φ u * b := by
  rcases (mass_nonneg hp φ u).lt_or_eq with h0 | h0
  · exact mul_le_mul_of_nonneg_left (h h0) h0.le
  · rw [← h0, zero_mul, zero_mul]

open Classical in
/-- **Steps 3-5** for a good value `ā` of `A`: if `X` and `Y` have min-entropy at least `k1` given
`A = ā`, then `SD((W, W'); (U, W')) ≤ ε_cb + ε_ie + 2ε_H` given `A = ā`. The two terms `ε_H` are the
probabilities of the events `𝓔₃` and `𝓔₄`. -/
theorem steps345 [Nonempty R] [Nonempty V] {cb : B3 → B3 → A → V} {E : B4 → R → O}
    {pre : V → R} {k1 k3 k4 c3 c4 b3 b5 εc εe εH : ℝ} (hcb : IsStrongCB cb k3 εc)
    (hE : IsSeededExt E k4 εe)
    (hpre : ∀ r, (univ.filter fun v => pre v = r).card * Fintype.card R = Fintype.card V)
    (hεe : 0 ≤ εe) (hεH : 0 < εH) (X Y : FinDist Q)
    (hX : HasMinEntropy X k1) (hY : HasMinEntropy Y k1) (x3 x3' y3 y3' : Q → B3) (y4 y4' : Q → B4)
    (hx3 : ∀ b, ((univ.filter fun x => x3 x = b).card : ℝ) ≤ 2 ^ c3)
    (hy3 : ∀ b, ((univ.filter fun y => y3 y = b).card : ℝ) ≤ 2 ^ c3)
    (hy4 : ∀ b, ((univ.filter fun y => y4 y = b).card : ℝ) ≤ 2 ^ c4)
    (hb3 : (Fintype.card (B3 × B3) : ℝ) ≤ 2 ^ b3) (hb5 : (Fintype.card O : ℝ) ≤ 2 ^ b5)
    (hk3 : k3 ≤ k1 - c3)
    (hk4 : k4 ≤ k1 - b3 - Real.logb 2 (1 / εH) - b5 - Real.logb 2 (1 / εH) - c4)
    {α α' : A} (hα : α ≠ α') :
    ∑ w, ∑ w', |∑ x, ∑ y, X.prob x * Y.prob y *
        devTerm (E (y4 y) (pre (cb (x3 x) (y3 y) α))) (E (y4' y) (pre (cb (x3' x) (y3' y) α'))) w w'|
      ≤ 2 * (εc + εe + 2 * εH) := by
  -- the components of `J`: first `(Y₃, Y₃')`, then `V'`, which is a function of `X`, then `W'`,
  -- which is a function of `Y`
  set f3 : Q → B3 × B3 := fun y => (y3 y, y3' y)
  set fV : B3 × B3 → Q → V := fun c x => cb (x3' x) c.2 α'
  set fW : V → Q → O := fun v' y => E (y4' y) (pre v')
  set P3 : B3 × B3 → ℝ := mass Y.prob f3
  set Yc : B3 × B3 → Q → ℝ := condLaw Y.prob f3
  set PV : B3 × B3 → V → ℝ := fun c => mass X.prob (fV c)
  set Xc : B3 × B3 → V → Q → ℝ := fun c => condLaw X.prob (fV c)
  set PW : B3 × B3 → V → O → ℝ := fun c v' => mass (Yc c) (fW v')
  set Yj : B3 × B3 → V → O → Q → ℝ := fun c v' => condLaw (Yc c) (fW v')
  have hYc0 : ∀ c y, 0 ≤ Yc c y := fun c => condLaw_nonneg Y.nonneg f3 c
  -- `D c v' w' = 2 SD(W ∣ J; U)`
  set D : B3 × B3 → V → O → ℝ := fun c v' w' => ∑ w, |∑ x, ∑ y, Xc c v' x * Yj c v' w' y *
    ((if E (y4 y) (pre (cb (x3 x) c.1 α)) = w then (1 : ℝ) else 0) - 1 / (Fintype.card O : ℝ))|
  set dV : B3 × B3 → V → ℝ := fun c v' =>
    ∑ v, |mass (Xc c v') (fun x => cb (x3 x) c.1 α) v - 1 / (Fintype.card V : ℝ)|
  -- Step 4: conditioning on `J`
  have hJ : ∀ w w', ∑ x, ∑ y, X.prob x * Y.prob y *
        devTerm (E (y4 y) (pre (cb (x3 x) (y3 y) α))) (E (y4' y) (pre (cb (x3' x) (y3' y) α'))) w w' =
      ∑ c, P3 c * ∑ v', PV c v' * (PW c v' w' * ∑ x, ∑ y, Xc c v' x * Yj c v' w' y *
        ((if E (y4 y) (pre (cb (x3 x) c.1 α)) = w then (1 : ℝ) else 0) -
          1 / (Fintype.card O : ℝ))) := by
    intro w w'
    have s1 : ∑ x, ∑ y, X.prob x * Y.prob y *
        devTerm (E (y4 y) (pre (cb (x3 x) (y3 y) α))) (E (y4' y) (pre (cb (x3' x) (y3' y) α'))) w w' =
        ∑ y, Y.prob y * ∑ x, X.prob x * devTerm (E (y4 y) (pre (cb (x3 x) (f3 y).1 α)))
          (E (y4' y) (pre (fV (f3 y) x))) w w' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [s1, sum_cond Y.nonneg f3 fun c y => ∑ x, X.prob x *
      devTerm (E (y4 y) (pre (cb (x3 x) c.1 α))) (E (y4' y) (pre (fV c x))) w w']
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    have s2 : ∑ y, Yc c y * ∑ x, X.prob x *
        devTerm (E (y4 y) (pre (cb (x3 x) c.1 α))) (E (y4' y) (pre (fV c x))) w w' =
        ∑ x, X.prob x * ∑ y, Yc c y *
          devTerm (E (y4 y) (pre (cb (x3 x) c.1 α))) (fW (fV c x) y) w w' := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    refine s2.trans ?_
    rw [sum_cond X.nonneg (fV c) fun v' x => ∑ y, Yc c y *
      devTerm (E (y4 y) (pre (cb (x3 x) c.1 α))) (fW v' y) w w']
    refine Finset.sum_congr rfl fun v' _ => ?_
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_cond (hYc0 c) (fW v') fun w'' y =>
      devTerm (E (y4 y) (pre (cb (x3 x) c.1 α))) w'' w w', Finset.sum_eq_single w']
    · simp only [devTerm, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by simp only [PW, Yj]; ring
    · intro w'' _ hw''; simp [devTerm, hw'']
    · simp
  -- the events `𝓔₃` and `𝓔₄`
  set L := Real.logb 2 (1 / εH)
  set bad3 : B3 × B3 → Prop := IsBad Y.prob f3 (k1 - b3 - L)
  set bad4 : B3 × B3 → V → O → Prop := fun c v' w' =>
    ¬ bad3 c ∧ IsBad (Yc c) (fW v') (k1 - b3 - L - b5 - L) w'
  have hE3 : ∑ c, P3 c * (if bad3 c then (1 : ℝ) else 0) ≤ εH :=
    prob_bad_le hY f3 (le_trans (by exact_mod_cast Finset.card_le_univ _) hb3) hεH
  have hbO : ∀ v', ((univ.image (fW v')).card : ℝ) ≤ 2 ^ b5 := fun v' =>
    le_trans (by exact_mod_cast Finset.card_le_univ _) hb5
  have hE4 : ∀ c v', 0 < P3 c → ∑ w', PW c v' w' * (if bad4 c v' w' then (1 : ℝ) else 0) ≤ εH := by
    intro c v' hc
    by_cases h3 : bad3 c
    · simp [bad4, h3, hεH.le]
    · have h4 : ∑ w', PW c v' w' *
          (if IsBad (Yc c) (fW v') (k1 - b3 - L - b5 - L) w' then (1 : ℝ) else 0) ≤ εH :=
        prob_bad_le (X := Y.cond f3 c hc) (k := k1 - b3 - L) (b := b5) (ε := εH)
          (hasMinEntropy_cond hc h3) (fW v') (hbO v') hεH
      refine le_trans (Finset.sum_le_sum fun w' _ =>
        mul_le_mul_of_nonneg_left ?_ (mass_nonneg (hYc0 c) (fW v') w')) h4
      by_cases h : IsBad (Yc c) (fW v') (k1 - b3 - L - b5 - L) w'
      · rw [ite_eq_left h]; split_ifs <;> norm_num
      · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
  -- Step 5: the bound for one value of `J`
  have hD : ∀ c v' w', 0 < P3 c → 0 < PV c v' → 0 < PW c v' w' → D c v' w' ≤
      dV c v' + 2 * εe + 2 * (if bad3 c then (1 : ℝ) else 0) +
        2 * (if bad4 c v' w' then (1 : ℝ) else 0) := by
    intro c v' w' h1 h2 h3
    have hdV : 0 ≤ dV c v' := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let XJ : FinDist Q := X.cond (fV c) v' h2
    let YJ : FinDist Q := (Y.cond f3 c h1).cond (fW v') w' h3
    have htriv : D c v' w' ≤ 2 := output_trivial XJ YJ fun x y => E (y4 y) (pre (cb (x3 x) c.1 α))
    by_cases hb : bad3 c
    · rw [ite_eq_left hb]
      have : (0 : ℝ) ≤ if bad4 c v' w' then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    by_cases hb' : bad4 c v' w'
    · rw [ite_eq_left hb', ite_eq_right hb]; linarith
    rw [ite_eq_right hb, ite_eq_right hb']
    have hent : HasMinEntropy YJ (k1 - b3 - L - b5 - L) :=
      hasMinEntropy_cond (X := Y.cond f3 c h1) h3 fun h => hb' ⟨hb, h⟩
    have := step5 hE hpre XJ YJ (fun x => cb (x3 x) c.1 α) y4 fun b =>
      (mass_le_of_fiber hent y4 hy4 b).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have : D c v' w' ≤ dV c v' + 2 * εe := this
    linarith
  -- Step 3
  have h3 : ∑ c, P3 c * ∑ v', PV c v' * dV c v' ≤ 2 * εc := by
    have hent : ∀ (Z : FinDist Q), HasMinEntropy Z k1 → ∀ f : Q → B3,
        (∀ b, ((univ.filter fun x => f x = b).card : ℝ) ≤ 2 ^ c3) →
        ∀ b, mass Z.prob f b ≤ 2 ^ (-k3) := fun Z hZ f hf b =>
      (mass_le_of_fiber hZ f hf b).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    exact step3 hcb X Y x3 x3' y3 y3' (hent X hX x3 hx3) (hent Y hY y3 hy3) hα
  have hP3 : ∑ c, P3 c = 1 := (Y.law f3).sum_one
  have hPV : ∀ c, ∑ v', PV c v' = 1 := fun c => (X.law (fV c)).sum_one
  -- the expectation over `J`
  calc _ = ∑ w, ∑ w', |∑ c, P3 c * ∑ v', PV c v' * (PW c v' w' * ∑ x, ∑ y, Xc c v' x *
        Yj c v' w' y * ((if E (y4 y) (pre (cb (x3 x) c.1 α)) = w then (1 : ℝ) else 0) -
          1 / (Fintype.card O : ℝ)))| :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => by rw [hJ]
    _ ≤ ∑ w, ∑ w', ∑ c, ∑ v', P3 c * (PV c v' * (PW c v' w' * |∑ x, ∑ y, Xc c v' x *
        Yj c v' w' y * ((if E (y4 y) (pre (cb (x3 x) c.1 α)) = w then (1 : ℝ) else 0) -
          1 / (Fintype.card O : ℝ))|)) := by
        refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun v' _ => ?_))
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (mass_nonneg Y.nonneg f3 c),
          abs_of_nonneg (mass_nonneg X.nonneg (fV c) v'),
          abs_of_nonneg (mass_nonneg (hYc0 c) (fW v') w')]
    _ = ∑ c, P3 c * ∑ v', PV c v' * ∑ w', PW c v' w' * D c v' w' := by
        rw [sum4_swap]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.sum_comm]
        simp only [D, Finset.mul_sum]
    _ ≤ ∑ c, P3 c * (∑ v', PV c v' * dV c v' + 2 * εe +
          2 * (if bad3 c then (1 : ℝ) else 0) + 2 * εH) := by
        refine Finset.sum_le_sum fun c _ => mass_mul_le Y.nonneg f3 c fun hc => ?_
        have hPW : ∀ v', ∑ w', PW c v' w' = 1 := fun v' =>
          ((Y.cond f3 c hc).law (fW v')).sum_one
        calc _ ≤ ∑ v', PV c v' * (dV c v' + 2 * εe +
                2 * (if bad3 c then (1 : ℝ) else 0) + 2 * εH) := by
              refine Finset.sum_le_sum fun v' _ => mass_mul_le X.nonneg (fV c) v' fun hv => ?_
              calc _ ≤ ∑ w', PW c v' w' * (dV c v' + 2 * εe +
                      2 * (if bad3 c then (1 : ℝ) else 0) +
                      2 * (if bad4 c v' w' then (1 : ℝ) else 0)) :=
                    Finset.sum_le_sum fun w' _ => mass_mul_le (hYc0 c) (fW v') w' fun hw =>
                      hD c v' w' hc hv hw
                _ = (dV c v' + 2 * εe + 2 * (if bad3 c then (1 : ℝ) else 0)) * ∑ w', PW c v' w' +
                      2 * ∑ w', PW c v' w' * (if bad4 c v' w' then (1 : ℝ) else 0) := by
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun w' _ => by ring
                _ ≤ _ := by rw [hPW]; linarith [hE4 c v' hc]
          _ = ∑ v', PV c v' * dV c v' + (2 * εe +
                2 * (if bad3 c then (1 : ℝ) else 0) + 2 * εH) * ∑ v', PV c v' := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun v' _ => by ring
          _ = _ := by rw [hPV]; ring
    _ = ∑ c, P3 c * ∑ v', PV c v' * dV c v' + (2 * εe + 2 * εH) * ∑ c, P3 c +
          2 * ∑ c, P3 c * (if bad3 c then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ ≤ _ := by rw [hP3]; linarith

end Explicit

end Cnmc
