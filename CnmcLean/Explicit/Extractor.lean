/-
# Two-source non-malleable extractors (§2.4: Definition 2.6 and the lemma on monotonicity)

The definition is stated for arbitrary finite types `Q` (sources) and `O` (outputs); the paper
uses `Q = {0,1}^n` and `O = {0,1}^ℓ`. In the proofs, distributions on finite types are real-valued
mass functions (`FinDist`), and probabilities are explicit finite sums. `Paper.IsNMExt` in
`Section2.lean` is the definition of the paper, and `NMExtLink.lean` proves that the two definitions
are equivalent.
-/
import CnmcLean.Model

open Finset

namespace Cnmc

namespace Explicit

/-- A probability distribution on a finite type, as a real-valued mass function. -/
structure FinDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  sum_one : ∑ a, prob a = 1

variable {Q O : Type*} [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O]

/-- `Pr[P(X, Y)]` for independent `X`, `Y`. -/
noncomputable def pr2 (X Y : FinDist Q) (P : Q → Q → Prop) [∀ x y, Decidable (P x y)] : ℝ :=
  ∑ x, ∑ y, if P x y then X.prob x * Y.prob y else 0

/-- `H_∞(X) ≥ k`. -/
def HasMinEntropy (X : FinDist Q) (k : ℝ) : Prop := ∀ x, X.prob x ≤ (2 : ℝ) ^ (-k)

/-- Definition 2.6: `Ext` is a `(k, ε)`-non-malleable two-source extractor. The displayed sum is
`SD((Ext(X,Y), Ext(g(X),h(Y))) ; (U, Ext(g(X),h(Y))))` with `U` uniform on `O` and
independent of `(X, Y)`. -/
def IsNMExt (Ext : Q → Q → O) (k ε : ℝ) : Prop :=
  ∀ X Y : FinDist Q, HasMinEntropy X k → HasMinEntropy Y k →
    ∀ g h : Q → Q, ((∀ x, g x ≠ x) ∨ (∀ y, h y ≠ y)) →
      (1 / 2) * ∑ a : O, ∑ b : O,
        |pr2 X Y (fun x y => Ext x y = a ∧ Ext (g x) (h y) = b) -
          1 / (Fintype.card O : ℝ) * pr2 X Y (fun x y => Ext (g x) (h y) = b)| ≤ ε

omit [DecidableEq Q] in
/-- Lemma 2.7, first claim (monotonicity in the entropy). -/
lemma IsNMExt.mono {Ext : Q → Q → O} {k k' ε : ℝ} (h : IsNMExt Ext k ε) (hk : k ≤ k') :
    IsNMExt Ext k' ε := by
  intro X Y hX hY g g' hg
  have : (2 : ℝ) ^ (-k') ≤ 2 ^ (-k) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact h X Y (fun x => (hX x).trans this) (fun x => (hY x).trans this) g g' hg

omit [DecidableEq Q] in
lemma IsNMExt.mono_error {Ext : Q → Q → O} {k ε ε' : ℝ} (h : IsNMExt Ext k ε) (hε : ε ≤ ε') :
    IsNMExt Ext k ε' := fun X Y hX hY g g' hg => (h X Y hX hY g g' hg).trans hε

omit [DecidableEq Q] in
lemma sum_fiber {β : Type*} [Fintype β] [DecidableEq β] (W : Q → Q → ℝ) (F : Q → Q → β)
    (φ : β → ℝ) :
    ∑ b, φ b * ∑ x, ∑ y, (if F x y = b then W x y else 0) = ∑ x, ∑ y, W x y * φ (F x y) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [mul_comm]

omit [DecidableEq Q] in
/-- Expectations of bounded test functions (Lemma A.1(b) applied to Definition 2.6). -/
lemma IsNMExt.test {Ext : Q → Q → O} {k ε : ℝ} (hE : IsNMExt Ext k ε)
    {X Y : FinDist Q} (hX : HasMinEntropy X k) (hY : HasMinEntropy Y k)
    {g h : Q → Q} (hgh : (∀ x, g x ≠ x) ∨ (∀ y, h y ≠ y))
    (φ : O → O → ℝ) (hφ : ∀ a b, |φ a b| ≤ 1) :
    |∑ x, ∑ y, X.prob x * Y.prob y * φ (Ext x y) (Ext (g x) (h y)) -
      1 / (Fintype.card O : ℝ) * ∑ a, ∑ x, ∑ y, X.prob x * Y.prob y * φ a (Ext (g x) (h y))|
      ≤ 2 * ε := by
  have h0 := hE X Y hX hY g h hgh
  have e1 : ∑ x, ∑ y, X.prob x * Y.prob y * φ (Ext x y) (Ext (g x) (h y)) =
      ∑ a, ∑ b, φ a b * pr2 X Y (fun x y => Ext x y = a ∧ Ext (g x) (h y) = b) := by
    rw [← sum_fiber (fun x y => X.prob x * Y.prob y) (fun x y => (Ext x y, Ext (g x) (h y)))
      (fun ab : O × O => φ ab.1 ab.2), Fintype.sum_prod_type]
    simp only [pr2, Prod.mk.injEq]
  have e2 : ∑ a, ∑ x, ∑ y, X.prob x * Y.prob y * φ a (Ext (g x) (h y)) =
      ∑ a, ∑ b, φ a b * pr2 X Y (fun x y => Ext (g x) (h y) = b) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (sum_fiber (fun x y => X.prob x * Y.prob y) (fun x y => Ext (g x) (h y)) (φ a)).symm
  rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ a : O, ∑ b : O,
        |pr2 X Y (fun x y => Ext x y = a ∧ Ext (g x) (h y) = b) -
          1 / (Fintype.card O : ℝ) * pr2 X Y (fun x y => Ext (g x) (h y) = b)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [show ∀ u v w c : ℝ, u * v - c * (u * w) = u * (v - c * w) by intros; ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hφ a b)
    _ ≤ 2 * ε := by linarith

/-- The uniform distribution on a nonempty finite set. -/
noncomputable def unifOn (A : Finset Q) (hA : A.Nonempty) : FinDist Q where
  prob x := if x ∈ A then 1 / (A.card : ℝ) else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    have : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp

lemma unifOn_minEntropy {A : Finset Q} (hA : A.Nonempty) {k : ℝ} (hk : (2 : ℝ) ^ k ≤ A.card) :
    HasMinEntropy (unifOn A hA) k := by
  intro x
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  simp only [unifOn]
  split_ifs
  · rw [Real.rpow_neg (by norm_num), ← one_div]
    exact one_div_le_one_div_of_le h2 hk
  · positivity

lemma sum_unifOn {A C : Finset Q} (hA : A.Nonempty) (hC : C.Nonempty) (F : Q → Q → ℝ) :
    ∑ x, ∑ y, (unifOn A hA).prob x * (unifOn C hC).prob y * F x y =
      (∑ x ∈ A, ∑ y ∈ C, F x y) / (A.card * C.card) := by
  simp only [unifOn]
  rw [Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ A)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ C)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      simp only [hx, hy, ite_true]
      field_simp
    · intro y _ hy; simp [hy]
  · intro x _ hx; simp [hx]

/-- A map without fixed points (the paper uses `s ↦ s ⊕ 1`). -/
lemma exists_fpf (Q : Type*) [DecidableEq Q] [Nontrivial Q] : ∃ σ : Q → Q, ∀ x, σ x ≠ x := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Q
  refine ⟨fun x => if x = a then b else a, fun x => ?_⟩
  by_cases h : x = a
  · simp [h, hab.symm]
  · simp [h, Ne.symm h]

/-- Non-malleability for uniform sources on large sets. The tampering functions need to be
fixed-point free only on the source sets. -/
lemma IsNMExt.count [Nontrivial Q] {Ext : Q → Q → O} {k ε : ℝ} (hE : IsNMExt Ext k ε)
    {A C : Finset Q} (hA : (2 : ℝ) ^ k ≤ A.card) (hC : (2 : ℝ) ^ k ≤ C.card)
    {g h : Q → Q} (hgh : (∀ x ∈ A, g x ≠ x) ∨ (∀ y ∈ C, h y ≠ y))
    (φ : O → O → ℝ) (hφ : ∀ a b, |φ a b| ≤ 1) :
    |∑ x ∈ A, ∑ y ∈ C, φ (Ext x y) (Ext (g x) (h y)) -
      1 / (Fintype.card O : ℝ) * ∑ a, ∑ x ∈ A, ∑ y ∈ C, φ a (Ext (g x) (h y))|
      ≤ 2 * ε * (A.card * C.card) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hA0 : (0 : ℝ) < A.card := h2.trans_le hA
  have hC0 : (0 : ℝ) < C.card := h2.trans_le hC
  have hAn : A.Nonempty := Finset.card_pos.1 (by exact_mod_cast hA0)
  have hCn : C.Nonempty := Finset.card_pos.1 (by exact_mod_cast hC0)
  obtain ⟨σ, hσ⟩ := exists_fpf Q
  set g' : Q → Q := fun x => if x ∈ A then g x else σ x
  set h' : Q → Q := fun x => if x ∈ C then h x else σ x
  have hgh' : (∀ x, g' x ≠ x) ∨ (∀ y, h' y ≠ y) := by
    rcases hgh with H | H
    · left; intro x; simp only [g']; split_ifs with hx
      · exact H x hx
      · exact hσ x
    · right; intro x; simp only [h']; split_ifs with hx
      · exact H x hx
      · exact hσ x
  have key := hE.test (unifOn_minEntropy hAn hA) (unifOn_minEntropy hCn hC) hgh' φ hφ
  have r : ∀ ψ : Q → Q → O → ℝ, ∑ x ∈ A, ∑ y ∈ C, ψ x y (Ext (g' x) (h' y)) =
      ∑ x ∈ A, ∑ y ∈ C, ψ x y (Ext (g x) (h y)) := by
    intro ψ
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    simp [g', h', hx, hy]
  simp only [sum_unifOn hAn hCn] at key
  rw [r (fun x y o => φ (Ext x y) o)] at key
  simp only [fun a => r (fun _ _ o => φ a o)] at key
  rw [← Finset.sum_div, ← mul_div_assoc, ← sub_div, abs_div, div_le_iff₀ (by positivity),
    abs_of_pos (by positivity : (0 : ℝ) < A.card * C.card)] at key
  exact key

/-- One-sided bound for events: `Pr[Ext(X,Y) ∈ T ∧ ω ∈ T'] ≤ (|T|/|O|)·Pr[ω ∈ T'] + ε`, in the
form of counts. -/
lemma IsNMExt.count_event [Nontrivial Q] [Nonempty O] {Ext : Q → Q → O} {k ε : ℝ}
    (hE : IsNMExt Ext k ε)
    {A C : Finset Q} (hA : (2 : ℝ) ^ k ≤ A.card) (hC : (2 : ℝ) ^ k ≤ C.card)
    {g h : Q → Q} (hgh : (∀ x ∈ A, g x ≠ x) ∨ (∀ y ∈ C, h y ≠ y)) (T T' : Finset O) :
    (((A ×ˢ C).filter (fun z => Ext z.1 z.2 ∈ T ∧ Ext (g z.1) (h z.2) ∈ T')).card : ℝ) ≤
      (T.card : ℝ) / Fintype.card O *
        ((A ×ˢ C).filter (fun z => Ext (g z.1) (h z.2) ∈ T')).card + ε * (A.card * C.card) := by
  have hO : (0 : ℝ) < Fintype.card O := by exact_mod_cast Fintype.card_pos
  set φ : O → O → ℝ := fun a b => 2 * (if a ∈ T ∧ b ∈ T' then 1 else 0) - 1
  have hφ : ∀ a b, |φ a b| ≤ 1 := by
    intro a b; simp only [φ]; split_ifs <;> norm_num
  have key := (abs_le.1 (hE.count hA hC hgh φ hφ)).2
  have c1 : (((A ×ˢ C).filter (fun z => Ext z.1 z.2 ∈ T ∧ Ext (g z.1) (h z.2) ∈ T')).card : ℝ) =
      ∑ x ∈ A, ∑ y ∈ C, (if Ext x y ∈ T ∧ Ext (g x) (h y) ∈ T' then (1 : ℝ) else 0) := by
    rw [← Finset.sum_product', Finset.sum_boole]
  have c2 : (T.card : ℝ) * ((A ×ˢ C).filter (fun z => Ext (g z.1) (h z.2) ∈ T')).card =
      ∑ a, ∑ x ∈ A, ∑ y ∈ C, (if a ∈ T ∧ Ext (g x) (h y) ∈ T' then (1 : ℝ) else 0) := by
    have : ∀ a, ∑ x ∈ A, ∑ y ∈ C, (if a ∈ T ∧ Ext (g x) (h y) ∈ T' then (1 : ℝ) else 0) =
        if a ∈ T then (((A ×ˢ C).filter (fun z => Ext (g z.1) (h z.2) ∈ T')).card : ℝ) else 0 := by
      intro a
      by_cases ha : a ∈ T
      · simp only [ha, true_and, ite_true]
        rw [← Finset.sum_product' (f := fun x y => if Ext (g x) (h y) ∈ T' then (1 : ℝ) else 0),
          Finset.sum_boole]
      · simp [ha]
    rw [Finset.sum_congr rfl fun a _ => this a]
    simp
  simp only [φ, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, mul_one] at key
  rw [← c1, ← c2] at key
  have e : 1 / (Fintype.card O : ℝ) * (2 * (T.card *
      ((A ×ˢ C).filter (fun z => Ext (g z.1) (h z.2) ∈ T')).card) -
        A.card * (Fintype.card O * C.card)) =
      2 * ((T.card : ℝ) / Fintype.card O *
        ((A ×ˢ C).filter (fun z => Ext (g z.1) (h z.2) ∈ T')).card) - A.card * C.card := by
    field_simp
  rw [e] at key
  linarith

omit [DecidableEq Q] in
/-- Lemma 2.7, second claim: a non-malleable extractor is a two-source extractor (stated for
the probability of an event). -/
lemma IsNMExt.plain [Nontrivial Q] [Nonempty O] {Ext : Q → Q → O} {k ε : ℝ}
    (hE : IsNMExt Ext k ε)
    {X Y : FinDist Q} (hX : HasMinEntropy X k) (hY : HasMinEntropy Y k) (T : Finset O) :
    pr2 X Y (fun x y => Ext x y ∈ T) ≤ (T.card : ℝ) / Fintype.card O + ε := by
  classical
  have hO : (0 : ℝ) < Fintype.card O := by exact_mod_cast Fintype.card_pos
  obtain ⟨σ, hσ⟩ := exists_fpf Q
  set φ : O → O → ℝ := fun a _ => 2 * (if a ∈ T then 1 else 0) - 1
  have hφ : ∀ a b, |φ a b| ≤ 1 := by
    intro a b; simp only [φ]; split_ifs <;> norm_num
  have key := (abs_le.1 (hE.test hX hY (g := σ) (h := σ) (Or.inl hσ) φ hφ)).2
  have tot : ∑ x, ∑ y, X.prob x * Y.prob y = 1 := by
    simp_rw [← Finset.mul_sum, Y.sum_one, mul_one]; exact X.sum_one
  have c1 : ∑ x, ∑ y, X.prob x * Y.prob y * φ (Ext x y) (Ext (σ x) (σ y)) =
      2 * pr2 X Y (fun x y => Ext x y ∈ T) - 1 := by
    simp only [φ, pr2, mul_sub, Finset.sum_sub_distrib, mul_one, tot, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have c2 : ∑ a, ∑ x, ∑ y, X.prob x * Y.prob y * φ a (Ext (σ x) (σ y)) =
      2 * T.card - Fintype.card O := by
    simp only [φ, ← Finset.sum_mul, tot, one_mul]
    simp [Finset.sum_sub_distrib, mul_comm]
  rw [c1, c2] at key
  have e : 1 / (Fintype.card O : ℝ) * (2 * T.card - Fintype.card O) =
      2 * ((T.card : ℝ) / Fintype.card O) - 1 := by field_simp
  rw [e] at key
  linarith

end Explicit

end Cnmc
