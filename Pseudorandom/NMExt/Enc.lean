/-
Part of the proof of (L1): the encoding of Chattopadhyay's thesis (2016), Section 11.2.4,
`enc(x) = (x, x^4 + x^2 + x)`, and the counting facts about it (Lemma 11.2.12, Claim 11.2.14,
Lemma 11.2.13).
-/
import Mathlib
import Pseudorandom.SumProduct4.Fp4

open Finset Polynomial
open scoped Pointwise

namespace NMExt

open SumProduct4

variable {p : ℕ} [Fact p.Prime]

section Roots

/-- A nonzero polynomial vanishes on at most `natDegree` points. -/
lemma card_roots_le (q : (ZMod p)[X]) (hq : q ≠ 0) (S : Finset (ZMod p)) (P : ZMod p → Prop)
    [DecidablePred P] (h : ∀ x ∈ S, P x → q.eval x = 0) : #(S.filter P) ≤ q.natDegree := by
  calc _ ≤ #q.roots.toFinset := card_le_card fun x hx => by
        rw [Multiset.mem_toFinset, mem_roots hq]
        exact h x (mem_filter.1 hx).1 (mem_filter.1 hx).2
    _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := card_roots' q

/-- A quartic that is not constant has at most `4` roots. -/
lemma card_quartic_roots_le (a₄ a₃ a₂ a₁ a₀ : ZMod p) (h : a₄ ≠ 0 ∨ a₃ ≠ 0 ∨ a₂ ≠ 0 ∨ a₁ ≠ 0)
    (S : Finset (ZMod p)) (P : ZMod p → Prop) [DecidablePred P]
    (hP : ∀ x ∈ S, P x → a₄ * x ^ 4 + a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = 0) :
    #(S.filter P) ≤ 4 := by
  set q : (ZMod p)[X] := C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
  have hdeg : q.natDegree ≤ 4 := by unfold q; compute_degree
  have hq : q ≠ 0 := by
    intro h0
    have c4 := congrArg (fun r : (ZMod p)[X] => r.coeff 4) h0
    have c3 := congrArg (fun r : (ZMod p)[X] => r.coeff 3) h0
    have c2 := congrArg (fun r : (ZMod p)[X] => r.coeff 2) h0
    have c1 := congrArg (fun r : (ZMod p)[X] => r.coeff 1) h0
    simp [q, coeff_X, coeff_C, coeff_X_pow] at c4 c3 c2 c1
    rcases h with h | h | h | h <;> contradiction
  refine (card_roots_le q hq S P fun x hx hPx => ?_).trans hdeg
  simp only [q, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  exact hP x hx hPx

end Roots

/-- `E(x) = x^4 + x^2 + x`, the second coordinate of `enc`. -/
def E (x : ZMod p) : ZMod p := x ^ 4 + x ^ 2 + x

/-- `(x₁, x₂) ↦ (enc x₁ + enc x₂, enc (f₁ x₁) + enc (f₂ x₂))`, as an element of `F_p^4`. -/
def Φ (f₁ f₂ : ZMod p → ZMod p) (z : ZMod p × ZMod p) : R4 p :=
  ![z.1 + z.2, E z.1 + E z.2, f₁ z.1 + f₂ z.2, E (f₁ z.1) + E (f₂ z.2)]

@[simp] lemma Φ_zero (f₁ f₂ : ZMod p → ZMod p) (z) : Φ f₁ f₂ z 0 = z.1 + z.2 := rfl
@[simp] lemma Φ_one (f₁ f₂ : ZMod p → ZMod p) (z) : Φ f₁ f₂ z 1 = E z.1 + E z.2 := rfl
@[simp] lemma Φ_two (f₁ f₂ : ZMod p → ZMod p) (z) : Φ f₁ f₂ z 2 = f₁ z.1 + f₂ z.2 := rfl
@[simp] lemma Φ_three (f₁ f₂ : ZMod p → ZMod p) (z) :
    Φ f₁ f₂ z 3 = E (f₁ z.1) + E (f₂ z.2) := rfl

lemma two_ne_zero' (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd (by norm_num) this; omega

lemma four_ne_zero' (hp : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  have : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero (two_ne_zero' hp) (two_ne_zero' hp)

/-- The pair sum `enc y₁ + enc y₂` determines `(y₁, y₂)` up to `4` possibilities
(proof of Lemma 11.2.12). -/
lemma card_pair_fiber_le (hp : 5 ≤ p) (S : Finset (ZMod p × ZMod p)) (t₁ t₂ : ZMod p) :
    #(S.filter fun y => y.1 + y.2 = t₁ ∧ E y.1 + E y.2 = t₂) ≤ 4 := by
  have h2 := two_ne_zero' hp
  set q : (ZMod p)[X] := X ^ 4 + X ^ 2 + X + (C t₁ - X) ^ 4 + (C t₁ - X) ^ 2 + (C t₁ - X) - C t₂
  have hdeg : q.natDegree = 4 := by unfold q; compute_degree!
  have hq : q ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; exact absurd hdeg (by norm_num)
  calc _ ≤ #((S.image Prod.fst).filter fun x => q.eval x = 0) := by
        refine card_le_card_of_injOn Prod.fst (fun y hy => ?_) (fun y hy y' hy' h => ?_)
        · obtain ⟨hyS, h1, h2⟩ := mem_filter.1 hy
          refine mem_filter.2 ⟨mem_image_of_mem _ hyS, ?_⟩
          have : y.2 = t₁ - y.1 := by rw [← h1]; ring
          simp only [q, eval_add, eval_sub, eval_pow, eval_X, eval_C]
          rw [← h2, this]; unfold E; ring
        · obtain ⟨-, h1, -⟩ := mem_filter.1 hy
          obtain ⟨-, h1', -⟩ := mem_filter.1 (Finset.mem_coe.1 hy')
          refine Prod.ext h ?_
          have := h1.trans h1'.symm; rw [h] at this; exact add_left_cancel this
    _ ≤ q.natDegree := card_roots_le q hq _ _ fun _ _ h => h
    _ = 4 := hdeg

/-- `E` takes each value at most `4` times. -/
lemma card_E_fiber_le (S : Finset (ZMod p)) (t : ZMod p) : #(S.filter fun y => E y = t) ≤ 4 :=
  card_quartic_roots_le 1 0 1 1 (-t) (Or.inl one_ne_zero) S _ fun x _ hx => by
    unfold E at hx; rw [← hx]; ring

/-- Counting pairs: if every row has at most `m` good elements, there are at most `|S₁| m`. -/
lemma card_filter_prod_le (S₁ S₂ : Finset (ZMod p)) (P : ZMod p × ZMod p → Prop)
    [DecidablePred P] (m : ℕ) (h : ∀ x ∈ S₁, #(S₂.filter fun y => P (x, y)) ≤ m) :
    #((S₁ ×ˢ S₂).filter P) ≤ #S₁ * m := by
  rw [card_filter, sum_product]
  calc _ = ∑ x ∈ S₁, #(S₂.filter fun y => P (x, y)) := by
        refine sum_congr rfl fun x _ => ?_; rw [card_filter]
    _ ≤ ∑ _x ∈ S₁, m := sum_le_sum h
    _ = #S₁ * m := by rw [sum_const, smul_eq_mul]

/-- **Claim 11.2.14** (in one count): if `f₁, f₂` take each value at most `T` times on `S₁, S₂`,
at most `10 p T` pairs `(x₁, x₂) ∈ S₁ × S₂` are mapped by `Φ` to a point with a zero
coordinate, that is, to a non-unit of `F_p^4`. -/
lemma card_not_unit_le (S₁ S₂ : Finset (ZMod p)) (f₁ f₂ : ZMod p → ZMod p) (T : ℕ) (hT : 1 ≤ T)
    (hT₂ : ∀ s, #(S₂.filter fun y => f₂ y = s) ≤ T) :
    #((S₁ ×ˢ S₂).filter fun z => ∃ i, Φ f₁ f₂ z i = 0) ≤ 10 * p * T := by
  have hS₁ : #S₁ ≤ p := by simpa [ZMod.card] using card_le_univ S₁
  have hrow : ∀ x ∈ S₁, #(S₂.filter fun y => ∃ i, Φ f₁ f₂ (x, y) i = 0) ≤ 10 * T := by
    intro x _
    have hsub : S₂.filter (fun y => ∃ i, Φ f₁ f₂ (x, y) i = 0) ⊆
        S₂.filter (fun y => x + y = 0) ∪ S₂.filter (fun y => E y = -E x) ∪
          S₂.filter (fun y => f₂ y = -f₁ x) ∪
            (S₂.filter fun y => E (f₂ y) = -E (f₁ x)) := by
      intro y hy
      obtain ⟨hyS, hy⟩ := mem_filter.1 hy
      obtain ⟨i, hi⟩ := hy
      simp only [mem_union, mem_filter]
      fin_cases i
      · left; left; left; exact ⟨hyS, hi⟩
      · left; left; right; exact ⟨hyS, by simp at hi; linear_combination hi⟩
      · left; right; exact ⟨hyS, by simp at hi; linear_combination hi⟩
      · right; exact ⟨hyS, by simp at hi; linear_combination hi⟩
    have h1 : #(S₂.filter fun y => x + y = 0) ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      have := (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
      exact add_left_cancel this
    have h2 := card_E_fiber_le S₂ (-E x)
    have h3 := hT₂ (-f₁ x)
    -- the last set: `f₂ y` lies in a set of at most `4` values, each taken at most `T` times
    have h4 : #(S₂.filter fun y => E (f₂ y) = -E (f₁ x)) ≤ 4 * T := by
      set V := (univ : Finset (ZMod p)).filter fun v => E v = -E (f₁ x)
      have hV : #V ≤ 4 := card_E_fiber_le _ _
      have : S₂.filter (fun y => E (f₂ y) = -E (f₁ x)) ⊆
          V.biUnion fun v => S₂.filter fun y => f₂ y = v := by
        intro y hy
        obtain ⟨hyS, hy⟩ := mem_filter.1 hy
        exact mem_biUnion.2 ⟨f₂ y, mem_filter.2 ⟨mem_univ _, hy⟩, mem_filter.2 ⟨hyS, rfl⟩⟩
      calc _ ≤ _ := card_le_card this
        _ ≤ ∑ v ∈ V, #(S₂.filter fun y => f₂ y = v) := card_biUnion_le
        _ ≤ ∑ _v ∈ V, T := sum_le_sum fun v _ => hT₂ v
        _ = #V * T := by rw [sum_const, smul_eq_mul]
        _ ≤ 4 * T := Nat.mul_le_mul_right _ hV
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
      _ ≤ 1 + 4 + T + 4 * T := by omega
      _ ≤ 10 * T := by omega
  calc _ ≤ #S₁ * (10 * T) := card_filter_prod_le S₁ S₂ _ _ hrow
    _ ≤ p * (10 * T) := Nat.mul_le_mul_right _ hS₁
    _ = 10 * p * T := by ring

section Subspace

variable (S₁ : Finset (ZMod p)) (f₁ : ZMod p → ZMod p) (T : ℕ)

/-- A set of more than `T` points on which `f₁` is constant cannot exist. -/
lemma not_const_of_card {S : Finset (ZMod p)} (hS : S ⊆ S₁) (hT₁ : ∀ s, #(S₁.filter fun y => f₁ y = s) ≤ T)
    (hcard : T < #S) (γ : ZMod p) : ¬ ∀ x ∈ S, f₁ x = γ := by
  intro h
  have : S ⊆ S₁.filter fun y => f₁ y = γ := fun x hx => mem_filter.2 ⟨hS hx, h x hx⟩
  have := (card_le_card this).trans (hT₁ γ); omega

/-- The first case of the end of the proof of Lemma 11.2.13: `A₁` is not contained in a subspace
`{(y₁, y₂, c₁ y₁, c₂ y₂)}`. Here `S` is a fibre `{x₁ : (x₁, α) ∈ G₁}` and `β = f₂ α`. -/
lemma not_subspace_a (hp : 5 ≤ p) {S : Finset (ZMod p)} (hS : S ⊆ S₁)
    (hT₁ : ∀ s, #(S₁.filter fun y => f₁ y = s) ≤ T) (hfix : ∀ x ∈ S₁, f₁ x ≠ x)
    (hcard : T + 17 ≤ #S) (α β c₁ c₂ : ZMod p)
    (h : ∀ x ∈ S, f₁ x + β = c₁ * (x + α) ∧ E (f₁ x) + E β = c₂ * (E x + E α)) : False := by
  set γ := c₁ * α - β
  have hf : ∀ x ∈ S, f₁ x = c₁ * x + γ := fun x hx => by
    have := (h x hx).1; simp only [γ]; linear_combination this
  by_cases hc : c₁ = 0
  · exact not_const_of_card S₁ f₁ T hS hT₁ (by omega) γ fun x hx => by rw [hf x hx, hc]; ring
  set a₄ := c₁ ^ 4 - c₂
  set a₃ := 4 * c₁ ^ 3 * γ
  set a₂ := 6 * c₁ ^ 2 * γ ^ 2 + c₁ ^ 2 - c₂
  set a₁ := 4 * c₁ * γ ^ 3 + 2 * c₁ * γ + c₁ - c₂
  set a₀ := γ ^ 4 + γ ^ 2 + γ + E β - c₂ * E α
  have hroot : ∀ x ∈ S, a₄ * x ^ 4 + a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = 0 := by
    intro x hx
    have h2 := (h x hx).2
    rw [hf x hx] at h2; unfold E at h2
    simp only [a₄, a₃, a₂, a₁, a₀, E]; linear_combination h2
  by_cases hall : a₄ ≠ 0 ∨ a₃ ≠ 0 ∨ a₂ ≠ 0 ∨ a₁ ≠ 0
  · have := card_quartic_roots_le a₄ a₃ a₂ a₁ a₀ hall S (fun _ => True) fun x hx _ => hroot x hx
    rw [filter_true_of_mem fun _ _ => trivial] at this; omega
  simp only [not_or, not_not] at hall
  obtain ⟨h4, h3, h2, h1⟩ := hall
  have hγ : γ = 0 := by
    have : 4 * c₁ ^ 3 * γ = 0 := h3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero (four_ne_zero' hp) (pow_ne_zero 3 hc))
    · exact h
  have hc₂ : c₁ = c₂ := by simp only [a₁, hγ] at h1; linear_combination h1
  have hc₂' : c₁ ^ 2 = c₂ := by simp only [a₂, hγ] at h2; linear_combination h2
  have hc1 : c₁ = 1 := by
    have : c₁ * (c₁ - 1) = 0 := by linear_combination hc₂' - hc₂
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hc
    · linear_combination h
  obtain ⟨x, hx⟩ : S.Nonempty := card_pos.1 (by omega)
  exact hfix x (hS hx) (by rw [hf x hx, hc1, hγ]; ring)

/-- The second case: `A₁` is not contained in a subspace `{(y₁, y₂, c₂ y₂, c₁ y₁)}`. -/
lemma not_subspace_b {S : Finset (ZMod p)} (hS : S ⊆ S₁)
    (hT₁ : ∀ s, #(S₁.filter fun y => f₁ y = s) ≤ T)
    (hcard : T + 17 ≤ #S) (α β c₁ c₂ : ZMod p)
    (h : ∀ x ∈ S, f₁ x + β = c₂ * (E x + E α) ∧ E (f₁ x) + E β = c₁ * (x + α)) : False := by
  set γ := c₂ * E α - β
  have hf : ∀ x ∈ S, f₁ x = c₂ * E x + γ := fun x hx => by
    have := (h x hx).1; simp only [γ]; linear_combination this
  by_cases hc : c₂ = 0
  · exact not_const_of_card S₁ f₁ T hS hT₁ (by omega) γ fun x hx => by rw [hf x hx, hc]; ring
  set q : (ZMod p)[X] := (C c₂ * (X ^ 4 + X ^ 2 + X) + C γ) ^ 4 +
    (C c₂ * (X ^ 4 + X ^ 2 + X) + C γ) ^ 2 + (C c₂ * (X ^ 4 + X ^ 2 + X) + C γ) + C (E β) -
      C c₁ * (X + C α)
  have hdeg : q.natDegree = 16 := by unfold q; compute_degree!
  have hq : q ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; exact absurd hdeg (by norm_num)
  have := card_roots_le q hq S (fun _ => True) fun x hx _ => by
    have h2 := (h x hx).2
    rw [hf x hx] at h2
    simp only [q, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    unfold E at h2 ⊢; linear_combination h2
  rw [filter_true_of_mem fun _ _ => trivial, hdeg] at this; omega

end Subspace

/-- The bound of Theorem 11.2.10 (`SumProduct4/Fp4.lean`) with `J = 2`. -/
noncomputable def spBound (L : ℝ) : ℝ :=
  (2 * ktBound L (kOne 2) + 1) ^ kOne 2 * ktBound L (kOne 2)

/-- **Lemma 11.2.13 with Theorem 11.2.10**: a large set `A` of units inside `Φ(G)`, with `Φ`
injective on `G ⊆ S₁ × S₂`, `f₁, f₂` taking each value at most `T` times and `f₁` without fixed
points, has `p^3 ≤ spBound L · |A|` as soon as `|A + A|, |A A| ≤ L |A|`. Here `N ≥ √p`, and the
largeness condition only asks `|A| ≥ 2L(4T²pN + p(T + 17))`: the projections are taken at size
about `p^{3/2}`, so that the exponent `J = 2` of Theorem 11.2.10 does not depend on the later
choice of `δ₁` (in the thesis the choice of `τ₀ < δ₁` is circular). -/
theorem encoded_growth (hp : 5 ≤ p) (S₁ S₂ : Finset (ZMod p)) (f₁ f₂ : ZMod p → ZMod p) (T : ℕ)
    (hT : 1 ≤ T) (hT₁ : ∀ s, #(S₁.filter fun y => f₁ y = s) ≤ T)
    (hT₂ : ∀ s, #(S₂.filter fun y => f₂ y = s) ≤ T) (hfix : ∀ x ∈ S₁, f₁ x ≠ x)
    (G : Finset (ZMod p × ZMod p)) (hG : G ⊆ S₁ ×ˢ S₂) (hinj : Set.InjOn (Φ f₁ f₂) G)
    (A : Finset (R4 p)ˣ) (hA : toR A ⊆ G.image (Φ f₁ f₂)) (N : ℕ) (hN : 4 ≤ N) (hNp : p ≤ N ^ 2)
    (L : ℝ) (hL : 1 ≤ L) (hsize : 2 * L * (4 * T ^ 2 * (p * N) + p * (T + 17) : ℕ) ≤ #A)
    (hadd : (#(toR A + toR A) : ℝ) ≤ L * #A) (hmul : (#(A * A) : ℝ) ≤ L * #A) :
    (p : ℝ) ^ 3 ≤ spBound L * #A := by
  have hApos : (0 : ℝ) < #A := by
    refine lt_of_lt_of_le ?_ hsize
    have : 0 < 4 * T ^ 2 * (p * N) + p * (T + 17) := by positivity
    have : (0 : ℝ) < (4 * T ^ 2 * (p * N) + p * (T + 17) : ℕ) := by exact_mod_cast this
    positivity
  have hJ : (p : ℝ) ≤ (N : ℝ) ^ ((3 / 2 : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    calc (p : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by exact_mod_cast hNp
      _ = (N : ℝ) ^ (2 : ℝ) := by norm_cast
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  refine theorem_11_2_10 hp N hN 2 hJ L hL A (card_pos.1 (by exact_mod_cast hApos)) hadd hmul ?_
  intro U₁ hU₁ hcard
  -- the pairs of `G` sent into `U₁`
  set G₁ := G.filter fun z => Φ f₁ f₂ z ∈ toR U₁
  have himG : G₁.image (Φ f₁ f₂) = toR U₁ := by
    ext x; constructor
    · intro hx; obtain ⟨z, hz, rfl⟩ := mem_image.1 hx; exact (mem_filter.1 hz).2
    · intro hx
      obtain ⟨z, hz, rfl⟩ := mem_image.1 (hA (image_subset_image hU₁ hx))
      exact mem_image_of_mem _ (mem_filter.2 ⟨hz, hx⟩)
  have hinj₁ : Set.InjOn (Φ f₁ f₂) G₁ := hinj.mono fun z hz => (mem_filter.1 hz).1
  have hG₁ : #G₁ = #U₁ := by rw [← card_toR, ← himG, card_image_of_injOn hinj₁]
  have hbig : 4 * T ^ 2 * (p * N) + p * (T + 17) ≤ #U₁ := by
    have : ((4 * T ^ 2 * (p * N) + p * (T + 17) : ℕ) : ℝ) ≤ #U₁ := by
      have h2 : 0 < 2 * L := by linarith
      nlinarith
    exact_mod_cast this
  have hmemS : ∀ z ∈ G₁, z.1 ∈ S₁ ∧ z.2 ∈ S₂ := fun z hz =>
    mem_product.1 (hG (mem_filter.1 hz).1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- first projection: fibres of size at most `4`
    have him : (toR U₁).image pr12 = G₁.image fun z => pr12 (Φ f₁ f₂ z) := by
      rw [← himG, image_image]; rfl
    have hfib : ∀ b ∈ G₁.image (fun z => pr12 (Φ f₁ f₂ z)),
        #(G₁.filter fun z => pr12 (Φ f₁ f₂ z) = b) ≤ 4 := by
      intro b _
      refine le_trans (card_le_card fun z hz => ?_) (card_pair_fiber_le hp G₁ b.1 b.2)
      obtain ⟨hz, hb⟩ := mem_filter.1 hz
      rw [← hb]; exact mem_filter.2 ⟨hz, rfl, rfl⟩
    have := card_le_mul_card_image G₁ 4 hfib
    rw [him]; nlinarith [Nat.zero_le (T ^ 2), Nat.one_le_pow 2 T hT]
  · -- second projection: fibres of size at most `4 T²`
    have him : (toR U₁).image pr34 = G₁.image fun z => pr34 (Φ f₁ f₂ z) := by
      rw [← himG, image_image]; rfl
    have hfib : ∀ b ∈ G₁.image (fun z => pr34 (Φ f₁ f₂ z)),
        #(G₁.filter fun z => pr34 (Φ f₁ f₂ z) = b) ≤ 4 * T ^ 2 := by
      intro b _
      set Y := (univ : Finset (ZMod p × ZMod p)).filter
        fun y => y.1 + y.2 = b.1 ∧ E y.1 + E y.2 = b.2
      have hY : #Y ≤ 4 := card_pair_fiber_le hp _ _ _
      have hsub : G₁.filter (fun z => pr34 (Φ f₁ f₂ z) = b) ⊆
          Y.biUnion fun y => (S₁.filter fun x => f₁ x = y.1) ×ˢ (S₂.filter fun x => f₂ x = y.2) := by
        intro z hz
        obtain ⟨hz, hb⟩ := mem_filter.1 hz
        refine mem_biUnion.2 ⟨(f₁ z.1, f₂ z.2), mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · rw [← hb]; rfl
        · rw [← hb]; rfl
        · exact mem_product.2 ⟨mem_filter.2 ⟨(hmemS z hz).1, rfl⟩,
            mem_filter.2 ⟨(hmemS z hz).2, rfl⟩⟩
      calc _ ≤ _ := card_le_card hsub
        _ ≤ _ := card_biUnion_le
        _ ≤ ∑ _y ∈ Y, T * T := sum_le_sum fun y _ => by
            rw [card_product]; exact Nat.mul_le_mul (hT₁ _) (hT₂ _)
        _ = #Y * (T * T) := by rw [sum_const, smul_eq_mul]
        _ ≤ 4 * T ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hY
    have := card_le_mul_card_image G₁ (4 * T ^ 2) hfib
    rw [him]
    have hT2 : 0 < 4 * T ^ 2 := by positivity
    by_contra hlt; rw [not_le] at hlt
    have : 4 * T ^ 2 * #(G₁.image fun z => pr34 (Φ f₁ f₂ z)) < 4 * T ^ 2 * (p * N) :=
      Nat.mul_lt_mul_of_pos_left hlt hT2
    omega
  all_goals
    -- a fibre `{x₁ : (x₁, α) ∈ G₁}` with at least `T + 17` points
    have hpig : ∃ α ∈ (univ : Finset (ZMod p)), T + 17 ≤ #(G₁.filter fun z => z.2 = α) := by
      refine exists_le_card_fiber_of_mul_le_card_of_maps_to (fun _ _ => mem_univ _) univ_nonempty ?_
      rw [card_univ, ZMod.card, hG₁]; nlinarith [Nat.zero_le (4 * T ^ 2 * (p * N))]
    obtain ⟨α, -, hα⟩ := hpig
    set S := (G₁.filter fun z => z.2 = α).image Prod.fst
    have hScard : T + 17 ≤ #S := by
      rw [card_image_of_injOn fun z hz z' hz' h => Prod.ext h
        ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm)]
      exact hα
    have hSsub : S ⊆ S₁ := fun x hx => by
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hx; exact (hmemS z (mem_filter.1 hz).1).1
    have hSmem : ∀ x ∈ S, Φ f₁ f₂ (x, α) ∈ toR U₁ := fun x hx => by
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
      obtain ⟨hz, hzα⟩ := mem_filter.1 hz
      have : z = (z.1, α) := Prod.ext rfl hzα
      rw [← this]; exact (mem_filter.1 hz).2
    rintro ⟨c₁, c₂, hc⟩
  · refine not_subspace_a S₁ f₁ T hp hSsub hT₁ hfix hScard α (f₂ α) c₁ c₂ fun x hx => ?_
    obtain ⟨h2, h3⟩ := hc _ (hSmem x hx)
    exact ⟨by simpa using h2, by simpa using h3⟩
  · refine not_subspace_b S₁ f₁ T hSsub hT₁ hScard α (f₂ α) c₁ c₂ fun x hx => ?_
    obtain ⟨h2, h3⟩ := hc _ (hSmem x hx)
    exact ⟨by simpa using h2, by simpa using h3⟩

/- `spBound` involves the huge exponent `kOne 2`: keep the elaborator from unfolding it. -/
attribute [irreducible] spBound

end NMExt
