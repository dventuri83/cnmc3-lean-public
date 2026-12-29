/-
# Non-malleable somewhere condensers with advice ([Li23, Definition 4.1])

A function `cond : X → A → (Fin t → R)` maps a source and an advice string to `t` rows.
[Li23, Definition 4.1] asks: if `H∞(X) ≥ k`, `X'` is any random variable (correlated with `X`) and
`α ≠ α'`, then `(cond(X, α), cond(X', α'))` is `ε`-close to a convex combination of random variables
`(Zⁱ, Z'ⁱ)` such that for every `i` there is a row `j` with `H∞(Zⁱ_j | Z'ⁱ_j = z) ≥ k'` for every
`z` in the support of `Z'ⁱ_j`.

We state it with measures, writing `θ = 2^{-k'}` (`IsNMSCond`): the law of the pair is bounded
below, pointwise, by a sum `Σ_j μ_j` of nonnegative measures of total mass at least `1 - ε`, where
`μ_j` satisfies the conditional bound `μ_j(z_j = u, z'_j = u') ≤ θ · μ_j(z'_j = u')` for row `j`.
This form implies the one of [Li23] with the same `ε` (`isNMSCond_sd`): normalising gives a convex
combination at statistical distance at most `ε`, and the conditional bound of `μ_j` is the
conditional min-entropy bound of each of its parts.

`isNMSCond_of_flat` reduces the definition to flat sources `X` (uniform on a set of size `l ≤ 2^k`)
and deterministic tampering `X' = f(X)`, as at the start of the proof of [Li23, Lemma 4.2].
-/
import Pseudorandom.FlatSources

open Finset

namespace AdvCB

section Defs

variable {X A R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] {t : ℕ}

/-- The conditional bound for row `j`: `μ(z_j = u, z'_j = u') ≤ θ · μ(z'_j = u')`. -/
def RowBound (j : Fin t) (θ : ℝ) (μ : (Fin t → R) × (Fin t → R) → ℝ) : Prop :=
  ∀ u u' : R, ∑ w, (if w.1 j = u ∧ w.2 j = u' then μ w else 0) ≤
    θ * ∑ w, (if w.2 j = u' then μ w else 0)

/-- The law of `(cond(X, α), cond(X', α'))`, where `P` is the law of `(X, X')`. -/
def condLaw (cond : X → A → Fin t → R) (P : X × X → ℝ) (α α' : A)
    (w : (Fin t → R) × (Fin t → R)) : ℝ :=
  ∑ x, if (cond x.1 α, cond x.2 α') = w then P x else 0

/-- The conclusion of [Li23, Definition 4.1] for one law `P` of `(X, X')` and one pair of advice
strings, in the measure form described in the header. -/
def CondGood (cond : X → A → Fin t → R) (θ ε : ℝ) (P : X × X → ℝ) (α α' : A) : Prop :=
  ∃ μ : Fin t → (Fin t → R) × (Fin t → R) → ℝ,
    (∀ j w, 0 ≤ μ j w) ∧ (∀ j, RowBound j θ (μ j)) ∧
    (∀ w, ∑ j, μ j w ≤ condLaw cond P α α' w) ∧ 1 - ε ≤ ∑ j, ∑ w, μ j w

/-- [Li23, Definition 4.1]: `cond` is a `(k, log(1/θ), ε)` non-malleable somewhere condenser with
advice. `P` is the joint law of `(X, X')`; only `X` must have min-entropy `k`. -/
def IsNMSCond (cond : X → A → Fin t → R) (k θ ε : ℝ) : Prop :=
  ∀ P : X × X → ℝ, (∀ x, 0 ≤ P x) → ∑ x, P x = 1 → (∀ x, ∑ x', P (x, x') ≤ (2 : ℝ) ^ (-k)) →
    ∀ α α' : A, α ≠ α' → CondGood cond θ ε P α α'

lemma sum_condLaw (cond : X → A → Fin t → R) (P : X × X → ℝ) (α α' : A) :
    ∑ w, condLaw cond P α α' w = ∑ x, P x := by
  unfold condLaw
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [sum_ite_eq]; simp

/-- The measure form implies the form of [Li23]: the law is `ε`-close to the normalised
`Σ_j μ_j`, a convex combination of the normalised `μ_j`. -/
lemma isNMSCond_sd {cond : X → A → Fin t → R} {θ ε : ℝ} {P : X × X → ℝ} {α α' : A}
    (hP1 : ∑ x, P x = 1) (hε : ε < 1) (h : CondGood cond θ ε P α α') :
    ∃ μ : Fin t → (Fin t → R) × (Fin t → R) → ℝ,
      (∀ j w, 0 ≤ μ j w) ∧ (∀ j, RowBound j θ (μ j)) ∧ ∑ j, ∑ w, μ j w = 1 ∧
      (1 / 2) * ∑ w, |condLaw cond P α α' w - ∑ j, μ j w| ≤ ε := by
  obtain ⟨μ, h0, hR, hle, hm⟩ := h
  set m := ∑ j, ∑ w, μ j w with hm_def
  have hL : ∑ w, condLaw cond P α α' w = 1 := by rw [sum_condLaw, hP1]
  have hm1 : m ≤ 1 := by
    rw [hm_def, sum_comm, ← hL]; exact sum_le_sum fun w _ => hle w
  have hm0 : 0 < m := by linarith
  refine ⟨fun j w => μ j w / m, fun j w => div_nonneg (h0 j w) hm0.le, fun j u u' => ?_, ?_, ?_⟩
  · have := hR j u u'
    simp only
    rw [show ∑ w, (if w.1 j = u ∧ w.2 j = u' then μ j w / m else 0) =
        (∑ w, if w.1 j = u ∧ w.2 j = u' then μ j w else 0) / m by
          rw [sum_div]; exact sum_congr rfl fun w _ => by split_ifs <;> simp,
      show ∑ w, (if w.2 j = u' then μ j w / m else 0) =
        (∑ w, if w.2 j = u' then μ j w else 0) / m by
          rw [sum_div]; exact sum_congr rfl fun w _ => by split_ifs <;> simp,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right this hm0.le
  · simp only [← sum_div]; exact div_self hm0.ne'
  · have hpt : ∀ w, |condLaw cond P α α' w - ∑ j, μ j w / m| ≤
        (condLaw cond P α α' w - ∑ j, μ j w) + (∑ j, μ j w) * (1 / m - 1) := by
      intro w
      have hs : 0 ≤ ∑ j, μ j w := sum_nonneg fun j _ => h0 j w
      have h1 : 1 ≤ 1 / m := by rw [le_div_iff₀ hm0]; linarith
      rw [← sum_div]
      calc _ = |(condLaw cond P α α' w - ∑ j, μ j w) - (∑ j, μ j w) * (1 / m - 1)| := by
            congr 1; field_simp; ring
        _ ≤ _ := by
            rw [abs_le]; constructor <;> nlinarith [hle w]
    have := sum_le_sum fun w (_ : w ∈ univ) => hpt w
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hL, sum_comm, ← hm_def] at this
    have h2 : m * (1 / m - 1) = 1 - m := by field_simp
    nlinarith

/-- Mixtures: if `P = Σ_c w_c P_c` and the conclusion holds for every `P_c` with errors `ε_c`, it
holds for `P` with error `Σ_c w_c ε_c`. -/
lemma condGood_mix {ι : Type*} [Fintype ι] {cond : X → A → Fin t → R} {θ : ℝ} {α α' : A}
    (wt : ι → ℝ) (hw : ∀ c, 0 ≤ wt c) (hw1 : ∑ c, wt c = 1) (Pc : ι → X × X → ℝ) (ε : ι → ℝ)
    (h : ∀ c, CondGood cond θ (ε c) (Pc c) α α') :
    CondGood cond θ (∑ c, wt c * ε c) (fun x => ∑ c, wt c * Pc c x) α α' := by
  choose μ h0 hR hle hm using h
  refine ⟨fun j w => ∑ c, wt c * μ c j w, fun j w => sum_nonneg fun c _ =>
    mul_nonneg (hw c) (h0 c j w), fun j u u' => ?_, fun w => ?_, ?_⟩
  · simp only
    calc _ = ∑ c, wt c * ∑ w, (if w.1 j = u ∧ w.2 j = u' then μ c j w else 0) := by
          simp_rw [mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun w _ => by split_ifs <;> simp
      _ ≤ ∑ c, wt c * (θ * ∑ w, (if w.2 j = u' then μ c j w else 0)) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hR c j u u') (hw c)
      _ = _ := by
          simp_rw [mul_sum]; rw [sum_comm]
          refine sum_congr rfl fun w _ => ?_
          split_ifs <;> simp [mul_sum]; exact sum_congr rfl fun c _ => by ring
  · calc ∑ j, ∑ c, wt c * μ c j w = ∑ c, wt c * ∑ j, μ c j w := by
          rw [sum_comm]; simp_rw [mul_sum]
      _ ≤ ∑ c, wt c * condLaw cond (Pc c) α α' w :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hle c w) (hw c)
      _ = _ := by
          unfold condLaw; simp_rw [mul_sum]; rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
  · calc 1 - ∑ c, wt c * ε c = ∑ c, wt c * (1 - ε c) := by
          simp_rw [mul_sub, mul_one]; rw [sum_sub_distrib, hw1]
      _ ≤ ∑ c, wt c * ∑ j, ∑ w, μ c j w :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hm c) (hw c)
      _ = _ := by
          simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [sum_comm]

/-- A stochastic kernel is a mixture of deterministic functions:
`Σ_f (Π_y K(y, f y)) · 1[f x = x'] = K(x, x')` when every row of `K` sums to `1`. -/
lemma kernel_mix (K : X → X → ℝ) (hK : ∀ y, ∑ j, K y j = 1) (x x' : X) :
    ∑ f : X → X, (if f x = x' then ∏ y, K y (f y) else 0) = K x x' := by
  set g : X → X → ℝ := fun y j => if y = x then (if j = x' then K y j else 0) else K y j
  have h1 : ∀ f : X → X, (if f x = x' then ∏ y, K y (f y) else 0) = ∏ y, g y (f y) := by
    intro f
    split_ifs with hf
    · exact prod_congr rfl fun y _ => by
        simp only [g]; split_ifs with hy <;> simp_all
    · symm; exact prod_eq_zero (mem_univ x) (by simp [g, hf])
  simp_rw [h1]
  rw [← Fintype.prod_sum]
  rw [prod_eq_single x]
  · simp [g]
  · intro y _ hy; simp [g, hy, hK]
  · simp

lemma sum_kernel_mix (K : X → X → ℝ) (hK : ∀ y, ∑ j, K y j = 1) :
    ∑ f : X → X, ∏ y, K y (f y) = 1 := by
  rw [← Fintype.prod_sum]; exact prod_eq_one fun y _ => hK y

/-- The reduction at the start of the proof of [Li23, Lemma 4.2]: it suffices to consider `X`
uniform on a set of size `l ≤ 2^k` and `X' = f(X)` for a function `f`. -/
theorem isNMSCond_of_flat [Nonempty X] {cond : X → A → Fin t → R} {k θ ε : ℝ} (l : ℕ+)
    (hl : (l : ℝ) ≤ (2 : ℝ) ^ k)
    (h : ∀ S : Finset X, #S = l → ∀ f : X → X, ∀ α α' : A, α ≠ α' →
      CondGood cond θ ε (fun x => if x.1 ∈ S ∧ f x.1 = x.2 then 1 / (l : ℝ) else 0) α α') :
    IsNMSCond cond k θ ε := by
  intro P hP0 hP1 hPk α α' hαα'
  set P1 : X → ℝ := fun x => ∑ x', P (x, x') with hP1_def
  have hP10 : ∀ x, 0 ≤ P1 x := fun x => sum_nonneg fun x' _ => hP0 _
  have hP1s : ∑ x, P1 x = 1 := by rw [← hP1, Fintype.sum_prod_type]
  set K : X → X → ℝ := fun x x' => if P1 x = 0 then (if x' = x then 1 else 0) else P (x, x') / P1 x
  have hK : ∀ y, ∑ j, K y j = 1 := by
    intro y; simp only [K]; split_ifs with hy
    · simp
    · rw [← sum_div]; exact div_self hy
  have hPK : ∀ x x', P (x, x') = P1 x * K x x' := by
    intro x x'
    by_cases hy : P1 x = 0
    · have := (sum_eq_zero_iff_of_nonneg fun x' _ => hP0 (x, x')).1 hy x' (mem_univ _)
      rw [this, hy, zero_mul]
    · simp only [K, hy, if_false]; field_simp
  -- the flat decomposition of `P1`
  let a : FinPMF X := ⟨P1, hP1s, fun x => hP10 x⟩
  have hmax : max_val a ≤ 1 / (l : ℝ) := by
    apply ciSup_le; intro x
    calc a x = P1 x := rfl
      _ ≤ (2 : ℝ) ^ (-k) := hPk x
      _ = 1 / (2 : ℝ) ^ k := by rw [Real.rpow_neg (by norm_num), one_div]
      _ ≤ 1 / (l : ℝ) := one_div_le_one_div_of_le (by exact_mod_cast l.pos) hl
  obtain ⟨wS, hwS⟩ := split_to_flat_sources a l hmax
  have hP1eq : ∀ x, P1 x = ∑ S : {S : Finset X // #S = l},
      wS S * (if x ∈ S.1 then 1 / (l : ℝ) else 0) := by
    intro x
    have := DFunLike.congr_fun hwS x
    rw [show P1 x = a x from rfl, ← this]
    show ∑ y ∈ univ, wS y * (Uniform _ x) = _
    exact sum_congr rfl fun S _ => by
      show wS S * (if x ∈ S.1 then (1 / (#S.1 : ℝ)) else 0) = _
      rw [S.2]
  -- `P` as a mixture of flat sources with deterministic tampering
  set wt : {S : Finset X // #S = l} × (X → X) → ℝ := fun c => wS c.1 * ∏ y, K y (c.2 y)
  have hKnn : ∀ y j, 0 ≤ K y j := by
    intro y j; simp only [K]; split_ifs
    · norm_num
    · norm_num
    · exact div_nonneg (hP0 _) (hP10 y)
  have hw : ∀ c, 0 ≤ wt c := fun c =>
    mul_nonneg (wS.nonneg) (prod_nonneg fun y _ => hKnn y _)
  have hw1 : ∑ c, wt c = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [wt, ← mul_sum, sum_kernel_mix K hK, mul_one]
    exact wS.sum_coe
  have hmix := condGood_mix wt hw hw1
    (fun c x => if x.1 ∈ c.1.1 ∧ c.2 x.1 = x.2 then 1 / (l : ℝ) else 0) (fun _ => ε)
    (fun c => h c.1.1 c.1.2 c.2 α α' hαα')
  have hε : ∑ c, wt c * ε = ε := by rw [← sum_mul, hw1, one_mul]
  have hPeq : (fun x => ∑ c, wt c *
      (if x.1 ∈ c.1.1 ∧ c.2 x.1 = x.2 then 1 / (l : ℝ) else 0)) = P := by
    funext x
    obtain ⟨x1, x2⟩ := x
    rw [hPK, hP1eq, ← kernel_mix K hK x1 x2, sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun S _ => sum_congr rfl fun f _ => ?_
    simp only [wt]
    by_cases h1 : x1 ∈ S.1 <;> by_cases h2 : f x1 = x2 <;> simp [h1, h2] <;> ring
  rw [hε, hPeq] at hmix
  exact hmix

/-- The count form of the conditional bound, for the part `G` of a flat source and a pair of rows
`e y = (z_j, z'_j)`: `#{y ∈ G : e y = (o, o')} ≤ θ · #{y ∈ G : (e y).2 = o'}`. -/
def CntBound {Y O : Type*} [DecidableEq O] (G : Finset Y) (e : Y → O × O) (θ : ℝ) : Prop :=
  ∀ o o' : O, (#(G.filter fun y => e y = (o, o')) : ℝ) ≤ θ * #(G.filter fun y => (e y).2 = o')

/-- Assembling `CondGood` for a flat source and a deterministic tampering function from disjoint
parts `G j ⊆ S`, where part `j` satisfies the count bound for row `j`, and the parts miss at most
`ε|S|` points of `S`. -/
theorem condGood_of_parts {cond : X → A → Fin t → R} {θ ε : ℝ} {l : ℕ+} {S : Finset X}
    (hS : #S = l) (f : X → X) (α α' : A) (G : Fin t → Finset X) (hGS : ∀ j, G j ⊆ S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (hcnt : ∀ j, CntBound (G j) (fun x => (cond x α j, cond (f x) α' j)) θ)
    (hmass : (#S : ℝ) - ∑ j, (#(G j) : ℝ) ≤ ε * #S) :
    CondGood cond θ ε (fun x => if x.1 ∈ S ∧ f x.1 = x.2 then 1 / (l : ℝ) else 0) α α' := by
  set F : X → (Fin t → R) × (Fin t → R) := fun x => (cond x α, cond (f x) α')
  have hl : (0 : ℝ) < l := by exact_mod_cast l.pos
  have hfib : ∀ (G : Finset X) (Q : (Fin t → R) × (Fin t → R) → Prop) [DecidablePred Q],
      ∑ w, (if Q w then ∑ x ∈ G, (if F x = w then 1 / (l : ℝ) else 0) else 0) =
        (#(G.filter fun x => Q (F x)) : ℝ) / l := by
    intro G Q _
    rw [card_filter, Nat.cast_sum, sum_div]
    calc _ = ∑ w, ∑ x ∈ G, (if Q w then (if F x = w then 1 / (l : ℝ) else 0) else 0) :=
          sum_congr rfl fun w _ => by split_ifs <;> simp
      _ = ∑ x ∈ G, ∑ w, (if F x = w then (if Q w then 1 / (l : ℝ) else 0) else 0) := by
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun w _ => by
            by_cases h1 : Q w <;> by_cases h2 : F x = w <;> simp [h1, h2]
      _ = _ := sum_congr rfl fun x _ => by
          rw [sum_ite_eq]; simp only [mem_univ, if_true]; split_ifs <;> simp
  refine ⟨fun j w => ∑ x ∈ G j, if F x = w then 1 / (l : ℝ) else 0,
    fun j w => sum_nonneg fun x _ => by positivity, fun j u u' => ?_, fun w => ?_, ?_⟩
  · have h1 := hfib (G j) (fun w => w.1 j = u ∧ w.2 j = u')
    have h2 := hfib (G j) (fun w => w.2 j = u')
    simp only at h1 h2 ⊢
    rw [h1, h2, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hl.le
    have := hcnt j u u'
    simp only [F, Prod.mk.injEq] at this ⊢
    exact this
  · rw [← sum_biUnion (fun i _ j _ hij => hdisj i j hij)]
    unfold condLaw
    rw [Fintype.sum_prod_type]
    calc ∑ x ∈ univ.biUnion G, (if F x = w then 1 / (l : ℝ) else 0)
        ≤ ∑ x ∈ S, (if F x = w then 1 / (l : ℝ) else 0) :=
          sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 fun j _ => hGS j)
            fun x _ _ => by positivity
      _ = ∑ x, (if x ∈ S then (if F x = w then 1 / (l : ℝ) else 0) else 0) := by
          rw [Finset.sum_ite_mem, univ_inter]
      _ = _ := by
          refine sum_congr rfl fun x1 _ => ?_
          symm
          calc _ = ∑ x2, (if f x1 = x2 then
                (if x1 ∈ S ∧ (cond x1 α, cond x2 α') = w then 1 / (l : ℝ) else 0) else 0) :=
                sum_congr rfl fun x2 _ => by
                  by_cases h1 : f x1 = x2 <;> by_cases h2 : x1 ∈ S <;>
                    by_cases h3 : (cond x1 α, cond x2 α') = w <;> simp [h1, h2, h3]
            _ = _ := by
                rw [sum_ite_eq]; simp only [mem_univ, if_true, F]
                by_cases h2 : x1 ∈ S <;> simp [h2]
  · have hm : ∀ j, ∑ w, ∑ x ∈ G j, (if F x = w then 1 / (l : ℝ) else 0) = #(G j) / (l : ℝ) := by
      intro j
      have := hfib (G j) (fun _ => True)
      simp only [if_true, filter_true_of_mem (fun x _ => trivial)] at this
      exact this
    simp_rw [hm, ← sum_div]
    rw [le_div_iff₀ hl, ← hS]
    linarith

end Defs

end AdvCB
