/-
# The modified extractor `Ext` (Definition C.27 and Theorem C.28(i))

The input is structured as `x = (x₁, x₃, x₄, x₀, x₅) ∈ L × B₃ × B₄ × K × B₅`, with `L = 𝔽_{2^{n₁}}`
and `K = 𝔽_{2^r}` in the application. The advice polynomial is `p_x(z) = x₀ + Σ_i c_i z^{i+1}`,
where `(c_i) = ι₂(x₃, x₄, x₅)` for an injective `ι₂`. This is the paper's `p_{x₂}`, up to the
choice of the injection: the free coefficient `x₀` is the paper's block `u^{(0)}`.

Here everything is generic: `π` is any additive surjection, `cb` any strong correlation breaker,
`E` any strong seeded extractor, `pre` any map with fibres of equal size (a prefix).
-/
import CnmcLean.Explicit.NMCell
import CnmcLean.Explicit.FieldProduct

open Finset Polynomial

namespace Cnmc

namespace Explicit

section Poly

variable {K : Type*} [Field K] [DecidableEq K] {Dm : ℕ}

/-- `c₀ + Σ_{i < Dm} c_i X^{i+1}`. -/
noncomputable def polyOf (c0 : K) (c : Fin Dm → K) : K[X] :=
  C c0 + ∑ i : Fin Dm, C (c i) * X ^ (i.val + 1)

lemma polyOf_eval (c0 : K) (c : Fin Dm → K) (z : K) :
    (polyOf c0 c).eval z = c0 + ∑ i : Fin Dm, c i * z ^ (i.val + 1) := by
  simp [polyOf, eval_finsetSum]

lemma polyOf_sub (c0 c0' : K) (c c' : Fin Dm → K) :
    polyOf c0 c - polyOf c0' c' = polyOf (c0 - c0') (c - c') := by
  simp only [polyOf, Pi.sub_apply, C_sub, sub_mul, Finset.sum_sub_distrib]
  ring

lemma polyOf_natDegree (c0 : K) (c : Fin Dm → K) : (polyOf c0 c).natDegree ≤ Dm := by
  unfold polyOf
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  exact i.isLt

lemma polyOf_ne_zero {c0 : K} {c : Fin Dm → K} (h : c0 ≠ 0 ∨ c ≠ 0) : polyOf c0 c ≠ 0 := by
  intro h0
  have hc : ∀ j : ℕ, (polyOf c0 c).coeff j = 0 := fun j => by rw [h0, coeff_zero]
  rcases h with h | h
  · apply h
    have := hc 0
    simpa [polyOf, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C] using this
  · apply h
    funext i
    have := hc (i.val + 1)
    simp only [polyOf, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj
      rw [if_neg]
      intro hij; exact hj (Fin.ext (by omega))
    · simp

/-- The roots of a nonzero `polyOf`. -/
lemma polyOf_roots {c0 : K} {c : Fin Dm → K} (h : c0 ≠ 0 ∨ c ≠ 0) :
    (polyOf c0 c).roots.toFinset.card ≤ Dm ∧
      ∀ z, c0 + ∑ i : Fin Dm, c i * z ^ (i.val + 1) = 0 → z ∈ (polyOf c0 c).roots.toFinset := by
  refine ⟨(Multiset.toFinset_card_le _).trans ((card_roots' _).trans (polyOf_natDegree _ _)),
    fun z hz => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots (polyOf_ne_zero h), IsRoot.def, polyOf_eval, hz]

end Poly

variable {L K B3 B4 B5 A V R O : Type*} [Field L] [Fintype L] [DecidableEq L]
  [Field K] [Fintype K] [DecidableEq K] [Fintype B3] [DecidableEq B3] [Fintype B4] [DecidableEq B4]
  [Fintype B5] [DecidableEq B5] [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  [Fintype R] [DecidableEq R] [Fintype O] [DecidableEq O] {Dm : ℕ}

/-- The structured input `(x₁, x₃, x₄, x₀, x₅)`. -/
abbrev Inp (L B3 B4 K B5 : Type*) := L × B3 × B4 × K × B5

/-- `(x₃, x₄, x₅)`. -/
def rest (u : Inp L B3 B4 K B5) : B3 × B4 × B5 := (u.2.1, u.2.2.1, u.2.2.2.2)

/-- `Σ_i c_i z^{i+1}` with `c = ι₂(x₃, x₄, x₅)`. -/
def tailP (ι2 : B3 × B4 × B5 → Fin Dm → K) (u : Inp L B3 B4 K B5) (z : K) : K :=
  ∑ i : Fin Dm, ι2 (rest u) i * z ^ (i.val + 1)

/-- The advice polynomial `P_u(z) = u₀ + Σ_i c_i z^{i+1}`. -/
def polP (ι2 : B3 × B4 × B5 → Fin Dm → K) (u : Inp L B3 B4 K B5) (z : K) : K :=
  u.2.2.2.1 + tailP ι2 u z

/-- Definition C.27: `Ext(x, y) = IExt(y₄, pre(AdvCB(x₃, y₃, α̃)))`, with
`α̃ = eA(x₁, y₁, p_x(z), p_y(z))` and `z = π(x₁ y₁)`. -/
def extT (π : L →+ K) (ι2 : B3 × B4 × B5 → Fin Dm → K) (eA : L × L × K × K → A)
    (cb : B3 → B3 → A → V) (E : B4 → R → O) (pre : V → R)
    (x y : Inp L B3 B4 K B5) : O :=
  E y.2.2.1 (pre (cb x.2.1 y.2.1 (eA (x.1, y.1, polP ι2 x (π (x.1 * y.1)),
    polP ι2 y (π (x.1 * y.1))))))

/-- Distinct inputs with the same first block have different advice polynomials. -/
lemma polP_roots {ι2 : B3 × B4 × B5 → Fin Dm → K} (hι2 : Function.Injective ι2)
    {u u' : Inp L B3 B4 K B5} (h1 : u.1 = u'.1) (hne : u ≠ u') :
    ∃ Rt : Finset K, Rt.card ≤ Dm ∧ ∀ z, polP ι2 u z = polP ι2 u' z → z ∈ Rt := by
  have hne' : u.2.2.2.1 - u'.2.2.2.1 ≠ 0 ∨ ι2 (rest u) - ι2 (rest u') ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨h0, hr⟩ := hc
    have hr' := hι2 (sub_eq_zero.1 hr)
    obtain ⟨a, b, c, d, e⟩ := u
    obtain ⟨a', b', c', d', e'⟩ := u'
    simp only [rest, Prod.mk.injEq] at hr' h1 h0
    exact hne (by rw [sub_eq_zero] at h0; simp_all)
  obtain ⟨hc, hz⟩ := polyOf_roots hne'
  refine ⟨_, hc, fun z hz' => hz z ?_⟩
  simp only [polP, tailP] at hz'
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  linear_combination hz'

/-- The trivial bound for a cell. -/
lemma devTerm_trivial {Q : Type*} [Fintype Q] (p q : Q → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x) (F F' : Q → Q → O) :
    ∑ w, ∑ w', |∑ x, ∑ y, p x * q y * devTerm (F x y) (F' x y) w w'| ≤
      2 * ((∑ x, p x) * ∑ y, q y) := by
  calc _ ≤ ∑ w, ∑ w', ∑ x, ∑ y, p x * q y * |devTerm (F x y) (F' x y) w w'| := by
        refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)))
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hp x) (hq y))]
    _ = ∑ x, ∑ y, p x * q y * ∑ w, ∑ w', |devTerm (F x y) (F' x y) w w'| := by
        rw [sum4_swap]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          simp only [Finset.mul_sum]
    _ ≤ ∑ x, ∑ y, p x * q y * 2 := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (sum_abs_devTerm _ _) (mul_nonneg (hp x) (hq y))
    _ = _ := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring

section Cells

variable (π : L →+ K) (ι2 : B3 × B4 × B5 → Fin Dm → K) (g h : Inp L B3 B4 K B5 → Inp L B3 B4 K B5)

/-- The `X`-part of the advice cell: `(x₁, x₁', p_x(z), p_{x'}(z'))`, where the `Y`-part fixes
`y₁, y₁'`. -/
def cellX (x : Inp L B3 B4 K B5) (aY : L × L × K × K) : L × L × K × K :=
  (x.1, (g x).1, polP ι2 x (π (x.1 * aY.1)), polP ι2 (g x) (π ((g x).1 * aY.2.1)))

/-- The `Y`-part of the advice cell. -/
def cellY (y : Inp L B3 B4 K B5) (aX : L × L × K × K) : L × L × K × K :=
  (y.1, (h y).1, polP ι2 y (π (aX.1 * y.1)), polP ι2 (h y) (π (aX.2.1 * (h y).1)))

lemma cell_iff (x y : Inp L B3 B4 K B5) (aX aY : L × L × K × K) :
    (cellX π ι2 g x aY = aX ∧ cellY π ι2 h y aX = aY) ↔
      (aX = (x.1, (g x).1, polP ι2 x (π (x.1 * y.1)), polP ι2 (g x) (π ((g x).1 * (h y).1))) ∧
       aY = (y.1, (h y).1, polP ι2 y (π (x.1 * y.1)), polP ι2 (h y) (π ((g x).1 * (h y).1)))) := by
  obtain ⟨a1, a2, a3, a4⟩ := aX
  obtain ⟨b1, b2, b3, b4⟩ := aY
  simp only [cellX, cellY, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩
    subst h1 h2 h5 h6
    exact ⟨⟨rfl, rfl, h3.symm, h4.symm⟩, ⟨rfl, rfl, h7.symm, h8.symm⟩⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩
    subst h1 h2 h5 h6
    exact ⟨⟨rfl, rfl, h3.symm, h4.symm⟩, ⟨rfl, rfl, h7.symm, h8.symm⟩⟩

lemma cell_partition (x y : Inp L B3 B4 K B5) :
    ∑ aX, ∑ aY, (if cellX π ι2 g x aY = aX then (1 : ℝ) else 0) *
      (if cellY π ι2 h y aX = aY then (1 : ℝ) else 0) = 1 := by
  have : ∀ aX aY, (if cellX π ι2 g x aY = aX then (1 : ℝ) else 0) *
      (if cellY π ι2 h y aX = aY then (1 : ℝ) else 0) =
      (if aX = (x.1, (g x).1, polP ι2 x (π (x.1 * y.1)), polP ι2 (g x) (π ((g x).1 * (h y).1)))
        then 1 else 0) *
      (if aY = (y.1, (h y).1, polP ι2 y (π (x.1 * y.1)), polP ι2 (h y) (π ((g x).1 * (h y).1)))
        then 1 else 0) := by
    intro aX aY
    rw [ite_zero_mul_ite_zero, ite_zero_mul_ite_zero, mul_one]
    exact if_congr (cell_iff π ι2 g h x y aX aY) rfl rfl
  simp_rw [this]
  simp [Finset.sum_ite_eq']

/-- `φ_{y₁,y₁'}(X)`, the `X`-part of the advice for fixed values of `(Y₁, Y₁')`. -/
def phiX (b : L × L) (x : Inp L B3 B4 K B5) : L × L × K × K := cellX π ι2 g x (b.1, b.2, 0, 0)

/-- The `Y`-part of the advice for fixed values of `(X₁, X₁')`. -/
def phiY (b : L × L) (y : Inp L B3 B4 K B5) : L × L × K × K := cellY π ι2 h y (b.1, b.2, 0, 0)

/-- `Pr[A = ā]`: the event `{A = ā}` is the product of an event for `X` and one for `Y`. -/
noncomputable def prA (X Y : FinDist (Inp L B3 B4 K B5)) (aX aY : L × L × K × K) : ℝ :=
  mass X.prob (phiX π ι2 g (aY.1, aY.2.1)) aX * mass Y.prob (phiY π ι2 h (aX.1, aX.2.1)) aY

/-- The law of total probability for `A`: `E[F(X, Y)] = ∑_ā Pr[A = ā] E[F(X, Y) ∣ A = ā]`, where `X` and
`Y` are independent given `A = ā`. -/
lemma sum_cells (X Y : FinDist (Inp L B3 B4 K B5))
    (F : L × L × K × K → L × L × K × K → Inp L B3 B4 K B5 → Inp L B3 B4 K B5 → ℝ) :
    ∑ x, ∑ y, X.prob x * Y.prob y * F (phiX π ι2 g (y.1, (h y).1) x) (phiY π ι2 h (x.1, (g x).1) y) x y =
      ∑ aX, ∑ aY, prA π ι2 g h X Y aX aY *
        ∑ x, ∑ y, condLaw X.prob (phiX π ι2 g (aY.1, aY.2.1)) aX x *
          condLaw Y.prob (phiY π ι2 h (aX.1, aX.2.1)) aY y * F aX aY x y := by
  have h1 : ∀ aX aY x y, prA π ι2 g h X Y aX aY *
      (condLaw X.prob (phiX π ι2 g (aY.1, aY.2.1)) aX x *
        condLaw Y.prob (phiY π ι2 h (aX.1, aX.2.1)) aY y * F aX aY x y) =
      X.prob x * Y.prob y * F aX aY x y *
        ((if cellX π ι2 g x aY = aX then (1 : ℝ) else 0) *
          (if cellY π ι2 h y aX = aY then (1 : ℝ) else 0)) := by
    intro aX aY x y
    have e1 := mass_mul_condLaw X.nonneg (phiX π ι2 g (aY.1, aY.2.1)) aX x
    have e2 := mass_mul_condLaw Y.nonneg (phiY π ι2 h (aX.1, aX.2.1)) aY y
    rw [prA, show ∀ a b c d f : ℝ, a * b * (c * d * f) = (a * c) * (b * d) * f from
      fun a b c d f => by ring, e1, e2,
      show phiX π ι2 g (aY.1, aY.2.1) x = cellX π ι2 g x aY from rfl,
      show phiY π ι2 h (aX.1, aX.2.1) y = cellY π ι2 h y aX from rfl]
    split_ifs <;> ring
  simp_rw [Finset.mul_sum, h1]
  rw [sum4_swap]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  -- exactly one pair `(aX, aY)` contributes
  have h2 : ∀ aX aY, X.prob x * Y.prob y * F aX aY x y *
      ((if cellX π ι2 g x aY = aX then (1 : ℝ) else 0) *
        (if cellY π ι2 h y aX = aY then (1 : ℝ) else 0)) =
      X.prob x * Y.prob y *
        F (phiX π ι2 g (y.1, (h y).1) x) (phiY π ι2 h (x.1, (g x).1) y) x y *
      ((if cellX π ι2 g x aY = aX then (1 : ℝ) else 0) *
        (if cellY π ι2 h y aX = aY then (1 : ℝ) else 0)) := by
    intro aX aY
    by_cases hc : cellX π ι2 g x aY = aX ∧ cellY π ι2 h y aX = aY
    · obtain ⟨e1, e2⟩ := (cell_iff π ι2 g h x y aX aY).1 hc
      rw [show phiX π ι2 g (y.1, (h y).1) x = aX from e1.symm,
        show phiY π ι2 h (x.1, (g x).1) y = aY from e2.symm]
    · rw [ite_zero_mul_ite_zero, ite_eq_right hc, mul_zero, mul_zero]
  simp_rw [h2, ← Finset.mul_sum]
  rw [cell_partition π ι2 g h x y, mul_one]

lemma prA_mul_const (X Y : FinDist (Inp L B3 B4 K B5)) (aX aY : L × L × K × K) (t : ℝ) :
    prA π ι2 g h X Y aX aY * ∑ x, ∑ y, condLaw X.prob (phiX π ι2 g (aY.1, aY.2.1)) aX x *
      condLaw Y.prob (phiY π ι2 h (aX.1, aX.2.1)) aY y * t = prA π ι2 g h X Y aX aY * t := by
  rcases (mass_nonneg X.nonneg (phiX π ι2 g (aY.1, aY.2.1)) aX).lt_or_eq with hx | hx
  · rcases (mass_nonneg Y.nonneg (phiY π ι2 h (aX.1, aX.2.1)) aY).lt_or_eq with hy | hy
    · congr 1
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_condLaw hy, mul_one]
      rw [sum_condLaw hx, one_mul]
    · rw [prA, ← hy, mul_zero, zero_mul, zero_mul]
  · rw [prA, ← hx, zero_mul, zero_mul, zero_mul]

end Cells

open Classical in
/-- Theorem C.28(i), the bound for the structured extractor:
`SD((W, W'); (U, W')) ≤ (D/2^r + B) + 4ε_H + ε_cb + ε_ie`. The first two terms bound the probability
that the two advice strings are equal (Step 1), and the term `4ε_H` accounts for the events
`𝓔₁, …, 𝓔₄`. -/
theorem extT_nm [Nonempty R] [Nonempty V] (π : L →+ K) (hπ : Function.Surjective π)
    {ι2 : B3 × B4 × B5 → Fin Dm → K} (hι2 : Function.Injective ι2)
    {eA : L × L × K × K → A} (heA : Function.Injective eA)
    {cb : B3 → B3 → A → V} {E : B4 → R → O} {pre : V → R}
    {k k3 k4 c3 c4 b1 b3 b5 εc εe εH s B : ℝ} (hcb : IsStrongCB cb k3 εc)
    (hE : IsSeededExt E k4 εe)
    (hpre : ∀ r, (univ.filter fun v => pre v = r).card * Fintype.card R = Fintype.card V)
    (hεc : 0 ≤ εc) (hεe : 0 ≤ εe) (hεH : 0 < εH) (hB : 0 ≤ B)
    (X Y : FinDist (Inp L B3 B4 K B5)) (hX : HasMinEntropy X k) (hY : HasMinEntropy Y k)
    (hs : ∀ l, (∑ x, if x.1 = l then X.prob x else 0) ≤ s)
    (ht : ∀ l, (∑ y, if y.1 = l then Y.prob y else 0) ≤ s)
    (hBst : Fintype.card K * Fintype.card L * s * s ≤ B ^ 2)
    (hc3 : ∀ b, ((univ.filter fun x : Inp L B3 B4 K B5 => x.2.1 = b).card : ℝ) ≤ 2 ^ c3)
    (hc4 : ∀ b, ((univ.filter fun x : Inp L B3 B4 K B5 => x.2.2.1 = b).card : ℝ) ≤ 2 ^ c4)
    (hb1 : (Fintype.card (L × L × K × K) : ℝ) ≤ 2 ^ b1)
    (hb3 : (Fintype.card (B3 × B3) : ℝ) ≤ 2 ^ b3) (hb5 : (Fintype.card O : ℝ) ≤ 2 ^ b5)
    (hk3 : k3 ≤ k - b1 - Real.logb 2 (1 / εH) - c3)
    (hk4 : k4 ≤ k - b1 - Real.logb 2 (1 / εH) - b3 - Real.logb 2 (1 / εH) - b5 -
      Real.logb 2 (1 / εH) - c4)
    (g h : Inp L B3 B4 K B5 → Inp L B3 B4 K B5) (hgh : (∀ x, g x ≠ x) ∨ (∀ y, h y ≠ y)) :
    ∑ w, ∑ w', |∑ x, ∑ y, X.prob x * Y.prob y *
        devTerm (extT π ι2 eA cb E pre x y) (extT π ι2 eA cb E pre (g x) (h y)) w w'| ≤
      2 * (Dm / Fintype.card K + B + 4 * εH + εc + εe) := by
  set ext := extT π ι2 eA cb E pre
  -- the advice strings as functions of the value `ā = (aX, aY)` of `A`
  set αc : L × L × K × K → L × L × K × K → A := fun aX aY => eA (aX.1, aY.1, aX.2.2.1, aY.2.2.1)
  set αc' : L × L × K × K → L × L × K × K → A :=
    fun aX aY => eA (aX.2.1, aY.2.1, aX.2.2.2, aY.2.2.2)
  set advEq : Inp L B3 B4 K B5 → Inp L B3 B4 K B5 → Prop := fun x y =>
    eA (x.1, y.1, polP ι2 x (π (x.1 * y.1)), polP ι2 y (π (x.1 * y.1))) =
      eA ((g x).1, (h y).1, polP ι2 (g x) (π ((g x).1 * (h y).1)),
        polP ι2 (h y) (π ((g x).1 * (h y).1)))
  -- Step 1: distinct advice
  have hstep1' : ∑ x, ∑ y, X.prob x * Y.prob y * (if advEq x y then (1 : ℝ) else 0) ≤
      Dm / Fintype.card K + B := by
    have hadv : ∀ x y, advEq x y → x.1 = (g x).1 ∧ y.1 = (h y).1 ∧
        polP ι2 x (π (x.1 * y.1)) = polP ι2 (g x) (π (x.1 * y.1)) ∧
        polP ι2 y (π (x.1 * y.1)) = polP ι2 (h y) (π (x.1 * y.1)) := by
      intro x y hxy
      have := heA hxy
      simp only [Prod.mk.injEq] at this
      obtain ⟨e1, e2, e3, e4⟩ := this
      refine ⟨e1, e2, ?_, ?_⟩
      · rw [e3, ← e1, ← e2]
      · rw [e4, ← e1, ← e2]
    rcases hgh with hg | hh
    · let Rt : Inp L B3 B4 K B5 → Finset K := fun x =>
        if h1 : x.1 = (g x).1 then Classical.choose (polP_roots hι2 h1 (hg x).symm) else ∅
      have hRt : ∀ x, (Rt x).card ≤ Dm := by
        intro x
        simp only [Rt]
        split_ifs with h1
        · exact (Classical.choose_spec (polP_roots hι2 h1 (hg x).symm)).1
        · simp
      have hle : ∀ x y, (if advEq x y then (1 : ℝ) else 0) ≤
          if π (x.1 * y.1) ∈ Rt x then (1 : ℝ) else 0 := by
        intro x y
        by_cases hxy : advEq x y
        · obtain ⟨e1, -, e3, -⟩ := hadv x y hxy
          have hm : π (x.1 * y.1) ∈ Rt x := by
            simp only [Rt, dif_pos e1]
            exact (Classical.choose_spec (polP_roots hι2 e1 (hg x).symm)).2 _ e3
          simp [hxy, hm]
        · simp only [hxy, ite_false]; split_ifs <;> norm_num
      refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hle x y) (mul_nonneg (X.nonneg x) (Y.nonneg y))) ?_
      exact field_product_hit π hπ X.prob Y.prob X.nonneg Y.nonneg X.sum_one Y.sum_one (fun x => x.1) (fun y => y.1) hB hs ht hBst
        Rt hRt
    · let Rt : Inp L B3 B4 K B5 → Finset K := fun y =>
        if h1 : y.1 = (h y).1 then Classical.choose (polP_roots hι2 h1 (hh y).symm) else ∅
      have hRt : ∀ y, (Rt y).card ≤ Dm := by
        intro y
        simp only [Rt]
        split_ifs with h1
        · exact (Classical.choose_spec (polP_roots hι2 h1 (hh y).symm)).1
        · simp
      have hle : ∀ x y, (if advEq x y then (1 : ℝ) else 0) ≤
          if π (y.1 * x.1) ∈ Rt y then (1 : ℝ) else 0 := by
        intro x y
        by_cases hxy : advEq x y
        · obtain ⟨-, e2, -, e4⟩ := hadv x y hxy
          have hm : π (y.1 * x.1) ∈ Rt y := by
            simp only [Rt, dif_pos e2]
            rw [mul_comm]
            exact (Classical.choose_spec (polP_roots hι2 e2 (hh y).symm)).2 _ e4
          simp [hxy, hm]
        · simp only [hxy, ite_false]; split_ifs <;> norm_num
      refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hle x y) (mul_nonneg (X.nonneg x) (Y.nonneg y))) ?_
      rw [Finset.sum_comm]
      have := field_product_hit π hπ Y.prob X.prob Y.nonneg X.nonneg Y.sum_one X.sum_one (fun y => y.1) (fun x => x.1) hB ht hs
        hBst Rt hRt
      refine le_trans (le_of_eq ?_) this
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  -- Step 2: fixing the advice; the events `𝓔₁` and `𝓔₂`
  set k1 := k - b1 - Real.logb 2 (1 / εH)
  set bad1 : L × L → L × L × K × K → Prop := fun b => IsBad X.prob (phiX π ι2 g b) k1
  set bad2 : L × L → L × L × K × K → Prop := fun b => IsBad Y.prob (phiY π ι2 h b) k1
  have himg : ∀ f : Inp L B3 B4 K B5 → L × L × K × K, ((univ.image f).card : ℝ) ≤ 2 ^ b1 :=
    fun f => le_trans (by exact_mod_cast Finset.card_le_univ _) hb1
  have hE1 : ∑ aX, ∑ aY, prA π ι2 g h X Y aX aY *
      (if bad1 (aY.1, aY.2.1) aX then (1 : ℝ) else 0) ≤ εH := by
    have e := sum_cells π ι2 g h X Y fun aX aY _ _ => if bad1 (aY.1, aY.2.1) aX then (1 : ℝ) else 0
    have e' : ∀ aX aY, prA π ι2 g h X Y aX aY * ∑ x, ∑ y,
        condLaw X.prob (phiX π ι2 g (aY.1, aY.2.1)) aX x *
          condLaw Y.prob (phiY π ι2 h (aX.1, aX.2.1)) aY y *
            (if bad1 (aY.1, aY.2.1) aX then (1 : ℝ) else 0) =
        prA π ι2 g h X Y aX aY * (if bad1 (aY.1, aY.2.1) aX then (1 : ℝ) else 0) :=
      fun aX aY => prA_mul_const π ι2 g h X Y aX aY _
    simp_rw [e'] at e
    rw [← e, Finset.sum_comm]
    calc _ = ∑ y, Y.prob y * ∑ x, X.prob x *
            (if bad1 (y.1, (h y).1) (phiX π ι2 g (y.1, (h y).1) x) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, mul_comm (Y.prob y)]; rfl
      _ ≤ ∑ y, Y.prob y * εH := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (Y.nonneg y)
          rw [← sum_mass X.prob (phiX π ι2 g (y.1, (h y).1))
            fun u => if bad1 (y.1, (h y).1) u then (1 : ℝ) else 0]
          exact prob_bad_le hX _ (himg _) hεH
      _ = εH := by rw [← Finset.sum_mul, Y.sum_one, one_mul]
  have hE2 : ∑ aX, ∑ aY, prA π ι2 g h X Y aX aY *
      (if bad2 (aX.1, aX.2.1) aY then (1 : ℝ) else 0) ≤ εH := by
    have e := sum_cells π ι2 g h X Y fun aX aY _ _ => if bad2 (aX.1, aX.2.1) aY then (1 : ℝ) else 0
    have e' : ∀ aX aY, prA π ι2 g h X Y aX aY * ∑ x, ∑ y,
        condLaw X.prob (phiX π ι2 g (aY.1, aY.2.1)) aX x *
          condLaw Y.prob (phiY π ι2 h (aX.1, aX.2.1)) aY y *
            (if bad2 (aX.1, aX.2.1) aY then (1 : ℝ) else 0) =
        prA π ι2 g h X Y aX aY * (if bad2 (aX.1, aX.2.1) aY then (1 : ℝ) else 0) :=
      fun aX aY => prA_mul_const π ι2 g h X Y aX aY _
    simp_rw [e'] at e
    rw [← e]
    calc _ = ∑ x, X.prob x * ∑ y, Y.prob y *
            (if bad2 (x.1, (g x).1) (phiY π ι2 h (x.1, (g x).1) y) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [← mul_assoc]; rfl
      _ ≤ ∑ x, X.prob x * εH := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (X.nonneg x)
          rw [← sum_mass Y.prob (phiY π ι2 h (x.1, (g x).1))
            fun u => if bad2 (x.1, (g x).1) u then (1 : ℝ) else 0]
          exact prob_bad_le hY _ (himg _) hεH
      _ = εH := by rw [← Finset.sum_mul, X.sum_one, one_mul]
  have hAdv : ∑ aX, ∑ aY, prA π ι2 g h X Y aX aY *
      (if αc aX aY = αc' aX aY then (1 : ℝ) else 0) ≤ Dm / Fintype.card K + B := by
    have e := sum_cells π ι2 g h X Y fun aX aY _ _ => if αc aX aY = αc' aX aY then (1 : ℝ) else 0
    simp_rw [prA_mul_const] at e
    rw [← e]
    exact hstep1'
  have hone : ∑ aX, ∑ aY, prA π ι2 g h X Y aX aY = 1 := by
    have e := sum_cells π ι2 g h X Y fun _ _ _ _ => 1
    simp_rw [prA_mul_const, mul_one] at e
    rw [← e]
    simp_rw [← Finset.mul_sum, Y.sum_one, mul_one]
    exact X.sum_one
  -- the output given `A = ā`
  set Δ : L × L × K × K → L × L × K × K → O → O → ℝ := fun aX aY w w' =>
    ∑ x, ∑ y, condLaw X.prob (phiX π ι2 g (aY.1, aY.2.1)) aX x *
      condLaw Y.prob (phiY π ι2 h (aX.1, aX.2.1)) aY y *
      devTerm (E y.2.2.1 (pre (cb x.2.1 y.2.1 (αc aX aY))))
        (E (h y).2.2.1 (pre (cb (g x).2.1 (h y).2.1 (αc' aX aY)))) w w'
  have htotal : ∀ w w', ∑ x, ∑ y, X.prob x * Y.prob y *
      devTerm (ext x y) (ext (g x) (h y)) w w' =
      ∑ aX, ∑ aY, prA π ι2 g h X Y aX aY * Δ aX aY w w' := fun w w' =>
    sum_cells π ι2 g h X Y fun aX aY x y =>
      devTerm (E y.2.2.1 (pre (cb x.2.1 y.2.1 (αc aX aY))))
        (E (h y).2.2.1 (pre (cb (g x).2.1 (h y).2.1 (αc' aX aY)))) w w'
  have hprA0 : ∀ aX aY, 0 ≤ prA π ι2 g h X Y aX aY := fun aX aY =>
    mul_nonneg (mass_nonneg X.nonneg _ _) (mass_nonneg Y.nonneg _ _)
  -- the bound for one value of `A`: trivial if it is not good, and Steps 3-5 if it is good
  have hcell : ∀ aX aY, prA π ι2 g h X Y aX aY * ∑ w, ∑ w', |Δ aX aY w w'| ≤
      prA π ι2 g h X Y aX aY * (2 * (εc + εe + 2 * εH) +
        2 * (if αc aX aY = αc' aX aY then (1 : ℝ) else 0) +
        2 * (if bad1 (aY.1, aY.2.1) aX then (1 : ℝ) else 0) +
        2 * (if bad2 (aX.1, aX.2.1) aY then (1 : ℝ) else 0)) := by
    intro aX aY
    rcases (mass_nonneg X.nonneg (phiX π ι2 g (aY.1, aY.2.1)) aX).lt_or_eq with hx | hx
    swap
    · rw [prA, ← hx, zero_mul, zero_mul, zero_mul]
    rcases (mass_nonneg Y.nonneg (phiY π ι2 h (aX.1, aX.2.1)) aY).lt_or_eq with hy | hy
    swap
    · rw [prA, ← hy, mul_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hprA0 aX aY)
    let Xa := X.cond _ aX hx
    let Ya := Y.cond _ aY hy
    have htriv : ∑ w, ∑ w', |Δ aX aY w w'| ≤ 2 := by
      have := devTerm_trivial Xa.prob Ya.prob Xa.nonneg Ya.nonneg
        (fun x y => E y.2.2.1 (pre (cb x.2.1 y.2.1 (αc aX aY))))
        (fun x y => E (h y).2.2.1 (pre (cb (g x).2.1 (h y).2.1 (αc' aX aY))))
      rwa [Xa.sum_one, Ya.sum_one, mul_one, mul_one] at this
    have hpos : 0 ≤ 2 * (εc + εe + 2 * εH) := by positivity
    have i1 : (0 : ℝ) ≤ if αc aX aY = αc' aX aY then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have i2 : (0 : ℝ) ≤ if bad1 (aY.1, aY.2.1) aX then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have i3 : (0 : ℝ) ≤ if bad2 (aX.1, aX.2.1) aY then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    by_cases h1 : αc aX aY = αc' aX aY
    · rw [ite_eq_left h1]; linarith
    by_cases h2 : bad1 (aY.1, aY.2.1) aX
    · rw [ite_eq_left h2]; linarith
    by_cases h3 : bad2 (aX.1, aX.2.1) aY
    · rw [ite_eq_left h3]; linarith
    have := steps345 (k1 := k1) hcb hE hpre hεe hεH Xa Ya (hasMinEntropy_cond hx h2)
      (hasMinEntropy_cond hy h3) (fun x => x.2.1) (fun x => (g x).2.1) (fun y => y.2.1)
      (fun y => (h y).2.1) (fun y => y.2.2.1) (fun y => (h y).2.2.1) hc3 hc3 hc4 hb3 hb5 hk3 hk4 h1
    have : ∑ w, ∑ w', |Δ aX aY w w'| ≤ 2 * (εc + εe + 2 * εH) := this
    linarith
  -- the expectation over `A`
  calc _ = ∑ w, ∑ w', |∑ aX, ∑ aY, prA π ι2 g h X Y aX aY * Δ aX aY w w'| :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => by rw [← htotal]
    _ ≤ ∑ w, ∑ w', ∑ aX, ∑ aY, prA π ι2 g h X Y aX aY * |Δ aX aY w w'| :=
        Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun aX _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun aY _ => by
              rw [abs_mul, abs_of_nonneg (hprA0 aX aY)])))
    _ = ∑ aX, ∑ aY, prA π ι2 g h X Y aX aY * ∑ w, ∑ w', |Δ aX aY w w'| := by
        rw [sum4_swap]; simp only [Finset.mul_sum]
    _ ≤ ∑ aX, ∑ aY, prA π ι2 g h X Y aX aY * (2 * (εc + εe + 2 * εH) +
          2 * (if αc aX aY = αc' aX aY then (1 : ℝ) else 0) +
          2 * (if bad1 (aY.1, aY.2.1) aX then (1 : ℝ) else 0) +
          2 * (if bad2 (aX.1, aX.2.1) aY then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun aX _ => Finset.sum_le_sum fun aY _ => hcell aX aY
    _ = 2 * (εc + εe + 2 * εH) * (∑ aX, ∑ aY, prA π ι2 g h X Y aX aY) +
          2 * (∑ aX, ∑ aY, prA π ι2 g h X Y aX aY *
            (if αc aX aY = αc' aX aY then (1 : ℝ) else 0)) +
          2 * (∑ aX, ∑ aY, prA π ι2 g h X Y aX aY *
            (if bad1 (aY.1, aY.2.1) aX then (1 : ℝ) else 0)) +
          2 * (∑ aX, ∑ aY, prA π ι2 g h X Y aX aY *
            (if bad2 (aX.1, aX.2.1) aY then (1 : ℝ) else 0)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun aX _ => Finset.sum_congr rfl fun aY _ => by ring
    _ ≤ _ := by rw [hone]; linarith

end Explicit

end Cnmc
