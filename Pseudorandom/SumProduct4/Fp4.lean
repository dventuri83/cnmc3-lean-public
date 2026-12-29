/-
Part of the proof of (L1). The sum-product estimate over `F_p^4` of Chattopadhyay's
thesis (2016), Lemma 11.2.26 and Theorem 11.2.10, for signed sums.
-/
import Mathlib
import Pseudorandom.SumProduct4.KatzTao
import Pseudorandom.SumProduct4.Fp2

open Finset Polynomial
open scoped Pointwise

namespace SumProduct4

section General
variable {R : Type*} [CommRing R] [DecidableEq R]

/-- Multiplication by a unit does not change cardinalities. -/
lemma card_image_mul_unit {u : R} (hu : IsUnit u) (S : Finset R) : #(S.image (u * ·)) = #S :=
  card_image_of_injective _ fun _ _ h => hu.mul_left_cancel h

/-- `|SPg B m d| ≤ |SP B k|` for `m, d ≤ k`, if `B` contains a unit. -/
lemma card_SPg_le_card_SP (B : Finset R) {b : R} (hb : b ∈ B) (hu : IsUnit b)
    {m d k : ℕ} (hm : m ≤ k) (hd : d ≤ k) : #(SPg B m d) ≤ #(SP B k) := by
  rw [← card_image_mul_unit (hu.pow (k - d)) (SPg B m d)]
  refine card_le_card fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  have := pow_mul_SPg hb (k - d) k d (SPg_mono d hm hy)
  rwa [Nat.sub_add_cancel hd] at this

end General

variable {p : ℕ} [Fact p.Prime]

/-- The ring `F_p^4`, with coordinatewise operations. -/
abbrev R4 (p : ℕ) := Fin 4 → ZMod p

/-- Projection on the first two coordinates. -/
def pr12 : R4 p →+* ZMod p × ZMod p := RingHom.prod (Pi.evalRingHom _ 0) (Pi.evalRingHom _ 1)

/-- Projection on the last two coordinates. -/
def pr34 : R4 p →+* ZMod p × ZMod p := RingHom.prod (Pi.evalRingHom _ 2) (Pi.evalRingHom _ 3)

@[simp] lemma pr12_apply (x : R4 p) : pr12 x = (x 0, x 1) := rfl
@[simp] lemma pr34_apply (x : R4 p) : pr34 x = (x 2, x 3) := rfl

/-- Case 1 of the proof of Lemma 11.2.26: if `SP B k` has more than `p^2` elements, then
`SP B (2k^2 + k)` has at least `p^3` elements. -/
lemma card_SP_ge_of_gt (B : Finset (R4 p)) {b : R4 p} (hb : b ∈ B) (hu : IsUnit b) (k : ℕ)
    (h12 : SP (B.image pr12) k = univ) (h34 : SP (B.image pr34) k = univ)
    (hgt : p ^ 2 < #(SP B k)) : p ^ 3 ≤ #(SP B (2 * k ^ 2 + k)) := by
  set S := SP B k
  have hS12 : S.image pr12 = univ := by rw [image_SPg]; exact h12
  have hS34 : S.image pr34 = univ := by rw [image_SPg]; exact h34
  -- `pr12` is not injective on `S`
  obtain ⟨z, hz, w, hw, hzw, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (t := (univ : Finset (ZMod p × ZMod p))) (by simpa [ZMod.card, sq] using hgt)
    (f := pr12) (fun _ _ => mem_univ _)
  set d := z - w
  have hd12 : pr12 d = 0 := by simp only [d, map_sub, h, sub_self]
  have hd0 : d 0 = 0 := by simpa using congrArg Prod.fst hd12
  have hd1 : d 1 = 0 := by simpa using congrArg Prod.snd hd12
  have hd23 : d 2 ≠ 0 ∨ d 3 ≠ 0 := by
    by_contra hc; push_neg at hc
    apply hzw; rw [← sub_eq_zero]; funext i; fin_cases i <;> simp [hd0, hd1, hc.1, hc.2, d]
  have hdS : d ∈ SPg B (k + k) k := SPg_sub_subset B k k k (sub_mem_sub hz hw)
  set T := S.image (b ^ k * ·) - S.image (d * ·)
  -- `T` lies in signed sums
  have hT : T ⊆ SPg B (k + (k + k) * k) (k + k) := by
    refine (sub_subset_sub ?_ ?_).trans (SPg_sub_subset B _ _ _)
    · intro x hx; obtain ⟨y, hy, rfl⟩ := mem_image.1 hx; exact pow_mul_SPg hb k k k hy
    · intro x hx; obtain ⟨y, hy, rfl⟩ := mem_image.1 hx; exact SPg_mul B _ _ _ _ (mul_mem_mul hdS hy)
  have hcardT : #T ≤ #(SP B (2 * k ^ 2 + k)) :=
    (card_le_card hT).trans (card_SPg_le_card_SP B hb hu (by nlinarith) (by nlinarith))
  refine le_trans ?_ hcardT
  -- every fibre of `pr12` on `T` has at least `p` elements
  have hfib : ∀ u : ZMod p × ZMod p, p ≤ #(T.filter fun t => pr12 t = u) := by
    intro u
    obtain ⟨v, hv⟩ := (hu.pow k).map (pr12 (p := p))
    obtain ⟨x, hx, hxu⟩ := mem_image.1 (hS12 ▸ mem_univ (((v⁻¹ : (ZMod p × ZMod p)ˣ) : ZMod p × ZMod p) * u))
    have hbx : pr12 (b ^ k * x) = u := by
      rw [map_mul, hxu, ← hv, ← mul_assoc, Units.mul_inv, one_mul]
    choose y hyS hy34 using fun s : ZMod p => mem_image.1 (hS34 ▸ mem_univ (s, s))
    have hinj : Function.Injective fun s : ZMod p => b ^ k * x - d * y s := by
      intro s s' hss
      have h2 := congrFun hss 2
      have h3 := congrFun hss 3
      have e2 : ∀ s, (y s) 2 = s := fun s => by simpa using congrArg Prod.fst (hy34 s)
      have e3 : ∀ s, (y s) 3 = s := fun s => by simpa using congrArg Prod.snd (hy34 s)
      simp only [Pi.sub_apply, Pi.mul_apply, e2, e3, sub_right_inj] at h2 h3
      rcases hd23 with h | h
      · exact mul_left_cancel₀ h h2
      · exact mul_left_cancel₀ h h3
    calc p = #(univ : Finset (ZMod p)) := by simp [ZMod.card]
      _ = #((univ : Finset (ZMod p)).image fun s => b ^ k * x - d * y s) :=
          (card_image_of_injective _ hinj).symm
      _ ≤ _ := card_le_card fun t ht => by
          obtain ⟨s, -, rfl⟩ := mem_image.1 ht
          refine mem_filter.2 ⟨sub_mem_sub (mem_image_of_mem _ hx) (mem_image_of_mem _ (hyS s)), ?_⟩
          rw [map_sub, hbx, map_mul, hd12, zero_mul, sub_zero]
  calc p ^ 3 = ∑ _u : ZMod p × ZMod p, p := by simp [ZMod.card]; ring
    _ ≤ ∑ u : ZMod p × ZMod p, #(T.filter fun t => pr12 t = u) := sum_le_sum fun u _ => hfib u
    _ = #T := (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm

/-- A quadratic `a X^2 - r X + s` with `a ≠ 0` has at most two roots. -/
lemma card_quadratic_roots_le (a r s : ZMod p) (ha : a ≠ 0) :
    #((univ : Finset (ZMod p)).filter fun x => a * x ^ 2 - r * x + s = 0) ≤ 2 := by
  set q : (ZMod p)[X] := C a * X ^ 2 + C (-r) * X + C s
  have hq : q.natDegree = 2 := natDegree_quadratic ha
  have hq0 : q ≠ 0 := by intro h; rw [h, natDegree_zero] at hq; exact absurd hq (by norm_num)
  calc _ ≤ #q.roots.toFinset := card_le_card fun x hx => by
        rw [Multiset.mem_toFinset, mem_roots hq0, IsRoot, eval_add, eval_add, eval_mul, eval_mul,
          eval_C, eval_C, eval_C, eval_pow, eval_X]
        have := (mem_filter.1 hx).2
        linear_combination this
    _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := card_roots' q
    _ = 2 := hq

/-- The counting step of Claim 11.2.30 (repaired). Let `c` be a coordinate and suppose that
for all `λ, μ` some `h ∈ H` has coordinates `h 0 = λ`, `h 1 = μ`, `h c = α λ + β μ`,
with `α β ≠ 0`. Then `(p - 1) p^2 ≤ 2 |H · H|`. -/
lemma card_mul_self_ge (H : Finset (R4 p)) (c : Fin 4) (α β : ZMod p) (hαβ : α * β ≠ 0)
    (hH : ∀ l m : ZMod p, ∃ h ∈ H, h 0 = l ∧ h 1 = m ∧ h c = α * l + β * m) :
    (p - 1) * p ^ 2 ≤ 2 * #(H * H) := by
  choose h hmem h0 h1 hc using hH
  set D : Finset (ZMod p × ZMod p × ZMod p) := ((univ : Finset (ZMod p)).filter (· ≠ 0)) ×ˢ ((univ : Finset (ZMod p)) ×ˢ (univ : Finset (ZMod p)))
  set ψ : ZMod p × ZMod p × ZMod p → ZMod p × ZMod p × ZMod p := fun x =>
    (x.1, x.2.1 * x.2.2, (α * x.1 + β * x.2.1) * (α + β * x.2.2))
  have hD : #D = (p - 1) * p ^ 2 := by
    simp only [D, card_product, card_univ, ZMod.card]
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; ring
  -- the image of `ψ` sits inside the projection of `H · H`
  set π : R4 p → ZMod p × ZMod p × ZMod p := fun x => (x 0, x 1, x c)
  have himg : D.image ψ ⊆ (H * H).image π := by
    intro y hy
    obtain ⟨⟨a, m, m'⟩, -, rfl⟩ := mem_image.1 hy
    refine mem_image.2 ⟨h a m * h 1 m', mul_mem_mul (hmem _ _) (hmem _ _), ?_⟩
    simp only [π, ψ, Pi.mul_apply, h0, h1, hc, mul_one]
  -- fibres of `ψ` on `D` have at most two elements
  have hfib : ∀ y ∈ D.image ψ, #(D.filter fun x => ψ x = y) ≤ 2 := by
    rintro ⟨a, s, t⟩ -
    rcases eq_or_ne a 0 with rfl | ha
    · calc _ = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            rintro ⟨a', m, m'⟩ hx hψ
            simp only [D, mem_product, mem_filter] at hx
            exact hx.1.2 (congrArg Prod.fst hψ)
        _ ≤ 2 := by norm_num
    set r := (t - α ^ 2 * a - β ^ 2 * s) / (α * β)
    refine le_trans ?_ (card_quadratic_roots_le a r s ha)
    refine card_le_card_of_injOn (fun x => x.2.2) (fun x hx => ?_) (fun x hx x' hx' hxx => ?_)
    · obtain ⟨a', m, m'⟩ := x
      simp only [coe_filter, Set.mem_setOf_eq, ψ, Prod.mk.injEq] at hx
      obtain ⟨-, rfl, hs, ht⟩ := hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      have hr : a' * m' + m = r := by
        rw [eq_div_iff hαβ, ← ht, ← hs]; ring
      rw [← hr, ← hs]; ring
    · obtain ⟨a₁, m₁, m₁'⟩ := x
      obtain ⟨a₂, m₂, m₂'⟩ := x'
      simp only [coe_filter, Set.mem_setOf_eq, ψ, Prod.mk.injEq] at hx hx'
      simp only at hxx
      subst hxx
      obtain ⟨-, ha₁, hs₁, ht₁⟩ := hx
      obtain ⟨-, ha₂, hs₂, ht₂⟩ := hx'
      subst ha₁ ha₂
      have hr : m₁ = m₂ := by
        have : α * β * (m₁ - m₂) = 0 := by linear_combination ht₁ - ht₂ - β ^ 2 * (hs₁ - hs₂)
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hαβ)
      rw [hr]
  have h1 := card_le_mul_card_image D 2 hfib
  have h2 := card_le_card himg
  have h3 : #((H * H).image π) ≤ #(H * H) := card_image_le
  omega

/-- If `|SP B (2k)| ≤ |SP B k|`, then `SP B k` is closed under addition. -/
lemma SP_add_self (B : Finset (R4 p)) {b : R4 p} (hb : b ∈ B) (hu : IsUnit b) (k : ℕ)
    (hk : #(SP B (2 * k)) ≤ #(SP B k)) : SP B k + SP B k = SP B k := by
  symm
  refine eq_of_subset_of_card_le (fun x hx => mem_add.2 ⟨x, hx, 0, zero_mem_SPg B k k, add_zero x⟩) ?_
  rw [SPg_add]
  exact (card_SPg_le_card_SP B hb hu (by omega) (by omega)).trans hk

/-- Structure of an additive subgroup `H` of `F_p^4` of size `p^2` that projects onto `F_p^2`
(proof of Lemma 11.2.26, Claim 11.2.29). -/
lemma structure_of_subgroup (H : Finset (R4 p)) (h0 : (0 : R4 p) ∈ H)
    (hneg : ∀ x ∈ H, -x ∈ H) (hadd : H + H = H) (hcard : #H ≤ p ^ 2)
    (himg : H.image pr12 = univ) :
    ∃ α₁ β₁ α₂ β₂ : ZMod p,
      (∀ h ∈ H, h 2 = α₁ * h 0 + β₁ * h 1 ∧ h 3 = α₂ * h 0 + β₂ * h 1) ∧
      ∀ l m : ZMod p, ∃ h ∈ H, h 0 = l ∧ h 1 = m ∧ h 2 = α₁ * l + β₁ * m ∧
        h 3 = α₂ * l + β₂ * m := by
  have haddm : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H := fun x hx y hy => hadd ▸ add_mem_add hx hy
  have hnsm : ∀ x ∈ H, ∀ n : ℕ, n • x ∈ H := fun x hx n => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [succ_nsmul]; exact haddm _ ih _ hx
  have hinj : Set.InjOn pr12 (H : Set (R4 p)) := by
    rw [← card_image_iff]
    refine le_antisymm card_image_le ?_
    rw [himg, card_univ, Fintype.card_prod, ZMod.card, ← sq]; exact hcard
  obtain ⟨v, hv, hv12⟩ := mem_image.1 (himg ▸ mem_univ ((1, 0) : ZMod p × ZMod p))
  obtain ⟨w, hw, hw12⟩ := mem_image.1 (himg ▸ mem_univ ((0, 1) : ZMod p × ZMod p))
  simp only [pr12_apply, Prod.mk.injEq] at hv12 hw12
  set e : ZMod p → ZMod p → R4 p := fun l m => l.val • v + m.val • w
  have he : ∀ l m, e l m ∈ H := fun l m => haddm _ (hnsm v hv _) _ (hnsm w hw _)
  have hei : ∀ l m (i : Fin 4), e l m i = l * v i + m * w i := fun l m i => by
    show (l.val • v) i + (m.val • w) i = _
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  refine ⟨v 2, w 2, v 3, w 3, fun h hh => ?_, fun l m => ⟨e l m, he l m, ?_, ?_, ?_, ?_⟩⟩
  · have : e (h 0) (h 1) = h := hinj (he _ _) hh (by
      simp only [pr12_apply, hei, hv12.1, hv12.2, hw12.1, hw12.2]; simp)
    rw [← this, hei, hei, hei, hei]
    simp [hv12.1, hv12.2, hw12.1, hw12.2]; constructor <;> ring
  all_goals simp [hei, hv12.1, hv12.2, hw12.1, hw12.2]; try ring

/-- The degree in the conclusion of Lemma 11.2.26. -/
def kOne (J : ℕ) : ℕ := 2 * (kTwo J ^ 2) ^ 2 + kTwo J ^ 2

lemma two_le_kTwo (J : ℕ) : 2 ≤ kTwo J := by
  unfold kTwo
  have h1 := mSteps_pos J
  have h2 : 1 ≤ 2 ^ (2 * mSteps J) := Nat.one_le_two_pow
  nlinarith

lemma card_SP_mono (B : Finset (R4 p)) {b : R4 p} (hb : b ∈ B) (hu : IsUnit b) {k k' : ℕ}
    (h : k ≤ k') : #(SP B k) ≤ #(SP B k') := card_SPg_le_card_SP B hb hu h h

/-- **Lemma 11.2.26 of Chattopadhyay's thesis**, for signed sums and with `p^3` in place of
`p^(7/3)`. Let `p ≥ 5`, `N ≥ 4`, `p ≤ N^((3/2)^J)`, and let `B ⊆ (F_p^*)^4` be nonempty with
`|Π₁₂ B| ≥ p N` and `|Π₃₄ B| ≥ p N`. Then `|SP B (kOne J)| ≥ p^3`, or `B` lies in a plane
`{(x₁, x₂, c₁ x₁, c₂ x₂)}` (form (a)) or `{(x₁, x₂, c₂ x₂, c₁ x₁)}` (form (b)). -/
theorem lemma_11_2_26 (hp : 5 ≤ p) (B : Finset (R4 p)) (hBu : ∀ x ∈ B, IsUnit x)
    (hne : B.Nonempty) (N : ℕ) (hN : 4 ≤ N) (J : ℕ) (hJ : (p : ℝ) ≤ (N : ℝ) ^ ((3 / 2 : ℝ) ^ J))
    (h12 : p * N ≤ #(B.image pr12)) (h34 : p * N ≤ #(B.image pr34)) :
    p ^ 3 ≤ #(SP B (kOne J)) ∨
      (∃ c₁ c₂ : ZMod p, ∀ x ∈ B, x 2 = c₁ * x 0 ∧ x 3 = c₂ * x 1) ∨
      (∃ c₁ c₂ : ZMod p, ∀ x ∈ B, x 2 = c₂ * x 1 ∧ x 3 = c₁ * x 0) := by
  obtain ⟨b, hb⟩ := hne
  have hu := hBu b hb
  set k₀ := kTwo J
  have hk₀ : 2 ≤ k₀ := two_le_kTwo J
  -- the projections of `SP B k` are everything for `k ≥ k₀`
  have hP12 : ∀ k, k₀ ≤ k → SP (B.image pr12) k = univ := fun k hk =>
    SP_Fp2_eq_univ hp _ (mem_image_of_mem _ hb) (hu.map _) N hN h12 J hJ k hk
  have hP34 : ∀ k, k₀ ≤ k → SP (B.image pr34) k = univ := fun k hk =>
    SP_Fp2_eq_univ hp _ (mem_image_of_mem _ hb) (hu.map _) N hN h34 J hJ k hk
  have hlow : ∀ k, k₀ ≤ k → p ^ 2 ≤ #(SP B k) := fun k hk => by
    have := card_image_le (s := SP B k) (f := pr12)
    rw [image_SPg] at this
    have e := hP12 k hk
    unfold SP at e
    rwa [e, card_univ, Fintype.card_prod, ZMod.card, ← sq] at this
  -- case 1
  have hcase1 : ∀ k, k₀ ≤ k → k ≤ k₀ ^ 2 → p ^ 2 < #(SP B k) → p ^ 3 ≤ #(SP B (kOne J)) :=
    fun k hk hk' hgt => (card_SP_ge_of_gt B hb hu k (hP12 k hk) (hP34 k hk) hgt).trans
      (card_SP_mono B hb hu (by unfold kOne; nlinarith))
  by_cases hA : p ^ 2 < #(SP B k₀)
  · exact Or.inl (hcase1 k₀ le_rfl (by nlinarith) hA)
  by_cases hB2 : p ^ 2 < #(SP B (2 * k₀))
  · exact Or.inl (hcase1 (2 * k₀) (by omega) (by nlinarith) hB2)
  by_cases hC : p ^ 2 < #(SP B (k₀ ^ 2))
  · exact Or.inl (hcase1 (k₀ ^ 2) (by nlinarith) le_rfl hC)
  push_neg at hA hB2 hC
  right
  -- case 2: `H = SP B k₀` is an additive subgroup of size `p^2`
  set H := SP B k₀
  have hHadd : H + H = H := SP_add_self B hb hu k₀ (hB2.trans (hlow k₀ le_rfl))
  obtain ⟨α₁, β₁, α₂, β₂, hHlin, hHall⟩ := structure_of_subgroup H (zero_mem_SPg B _ _)
    (fun x hx => neg_mem_SPg hx) hHadd hA (by rw [image_SPg]; exact hP12 k₀ le_rfl)
  -- `|H · H| ≤ p^2`
  have hHH : #(H * H) ≤ p ^ 2 :=
    (card_le_card (SPg_mul B k₀ k₀ k₀ k₀)).trans
      ((card_SPg_le_card_SP B hb hu (by nlinarith) (by nlinarith)).trans hC)
  have hcount : ∀ (c : Fin 4) (α β : ZMod p), α * β ≠ 0 →
      (∀ l m : ZMod p, ∃ h ∈ H, h 0 = l ∧ h 1 = m ∧ h c = α * l + β * m) → False := by
    intro c α β hαβ hH
    have := card_mul_self_ge H c α β hαβ hH
    have h2 : (p - 1) * p ^ 2 ≤ 2 * p ^ 2 := this.trans (by omega)
    have hp2 : 0 < p ^ 2 := by positivity
    have : p - 1 ≤ 2 := Nat.le_of_mul_le_mul_right h2 hp2
    omega
  have h1 : α₁ * β₁ = 0 := by
    by_contra h
    exact hcount 2 α₁ β₁ h fun l m => by
      obtain ⟨x, hx, h0, h1, h2, -⟩ := hHall l m; exact ⟨x, hx, h0, h1, h2⟩
  have h2 : α₂ * β₂ = 0 := by
    by_contra h
    exact hcount 3 α₂ β₂ h fun l m => by
      obtain ⟨x, hx, h0, h1, -, h3⟩ := hHall l m; exact ⟨x, hx, h0, h1, h3⟩
  -- the projection of `H` on the last two coordinates is everything
  have hH34 : H.image pr34 = univ := by rw [image_SPg]; exact hP34 k₀ le_rfl
  obtain ⟨z, hz, hz34⟩ := mem_image.1 (hH34 ▸ mem_univ ((1, 0) : ZMod p × ZMod p))
  obtain ⟨z', hz', hz'34⟩ := mem_image.1 (hH34 ▸ mem_univ ((0, 1) : ZMod p × ZMod p))
  simp only [pr34_apply, Prod.mk.injEq] at hz34 hz'34
  obtain ⟨hz2, hz3⟩ := hHlin z hz
  obtain ⟨hz'2, hz'3⟩ := hHlin z' hz'
  -- `x · b^(k₀-1) ∈ H` for `x ∈ B`
  set y := b ^ (k₀ - 1)
  have hy : IsUnit y := hu.pow _
  have hyi : ∀ i : Fin 4, y i ≠ 0 := fun i => (hy.map (Pi.evalRingHom (fun _ => ZMod p) i)).ne_zero
  have hxy : ∀ x ∈ B, x * y ∈ H := fun x hx => by
    refine pow_subset_SPg B k₀ (by omega) ?_
    have : B ^ k₀ = B * B ^ (k₀ - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; exact mul_mem_mul hx (pow_mem_pow hb)
  rcases mul_eq_zero.1 h1 with hα₁ | hβ₁
  · -- `α₁ = 0`: form (b)
    have hβ₁ : β₁ ≠ 0 := by intro h; rw [hα₁, h] at hz2; simp at hz2; exact one_ne_zero (hz34.1 ▸ hz2)
    have hz'1 : z' 1 = 0 := by
      rw [hα₁, zero_mul, zero_add, hz'34.1] at hz'2
      exact (mul_eq_zero.1 hz'2.symm).resolve_left hβ₁
    have hα₂ : α₂ ≠ 0 := by
      intro h; rw [h, hz'1, hz'34.2] at hz'3; simp at hz'3
    have hβ₂ : β₂ = 0 := (mul_eq_zero.1 h2).resolve_left hα₂
    refine Or.inr ⟨α₂ * y 0 * (y 3)⁻¹, β₁ * y 1 * (y 2)⁻¹, fun x hx => ?_⟩
    obtain ⟨e2, e3⟩ := hHlin _ (hxy x hx)
    simp only [Pi.mul_apply, hα₁, hβ₂, zero_mul, zero_add, add_zero] at e2 e3
    constructor
    · field_simp [hyi 2]; linear_combination e2
    · field_simp [hyi 3]; linear_combination e3
  · -- `β₁ = 0`: form (a)
    have hα₁ : α₁ ≠ 0 := by intro h; rw [h, hβ₁] at hz2; simp at hz2; exact one_ne_zero (hz34.1 ▸ hz2)
    have hz'0 : z' 0 = 0 := by
      rw [hβ₁, zero_mul, add_zero, hz'34.1] at hz'2
      exact (mul_eq_zero.1 hz'2.symm).resolve_left hα₁
    have hβ₂ : β₂ ≠ 0 := by
      intro h; rw [h, hz'0, hz'34.2] at hz'3; simp at hz'3
    have hα₂ : α₂ = 0 := (mul_eq_zero.1 h2).resolve_right hβ₂
    refine Or.inl ⟨α₁ * y 0 * (y 2)⁻¹, β₂ * y 1 * (y 3)⁻¹, fun x hx => ?_⟩
    obtain ⟨e2, e3⟩ := hHlin _ (hxy x hx)
    simp only [Pi.mul_apply, hβ₁, hα₂, zero_mul, zero_add, add_zero] at e2 e3
    constructor
    · field_simp [hyi 2]; linear_combination e2
    · field_simp [hyi 3]; linear_combination e3

section General
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma nsmul_mem_nsmul' {X : Finset G} {x : G} (hx : x ∈ X) : ∀ n : ℕ, n • x ∈ n • X
  | 0 => by simp
  | n + 1 => by rw [succ_nsmul, succ_nsmul]; exact add_mem_add (nsmul_mem_nsmul' hx n) hx

lemma card_le_card_nsmul_sub {X : Finset G} {x₀ : G} (hx₀ : x₀ ∈ X) {k : ℕ} (hk : 1 ≤ k) :
    #X ≤ #(k • X - k • X) := by
  rw [← card_image_of_injective X (add_left_injective ((k - 1) • x₀ - k • x₀))]
  refine card_le_card fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  have h1 : x + (k - 1) • x₀ ∈ k • X := by
    have : k • X = X + (k - 1) • X := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      exact succ_nsmul' X (k - 1)
    rw [this]; exact add_mem_add hx (nsmul_mem_nsmul' hx₀ _)
  rw [show x + ((k - 1) • x₀ - k • x₀) = (x + (k - 1) • x₀) - k • x₀ by abel]
  exact sub_mem_sub h1 (nsmul_mem_nsmul' hx₀ k)

lemma card_add_le_card_nsmul_sub {X : Finset G} {x₀ : G} (hx₀ : x₀ ∈ X) {k : ℕ} (hk : 2 ≤ k) :
    #(X + X) ≤ #(k • X - k • X) := by
  rw [← card_image_of_injective (X + X) (add_left_injective ((k - 2) • x₀ - k • x₀))]
  refine card_le_card fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
  have h1 : y + (k - 2) • x₀ ∈ k • X := by
    have : k • X = (X + X) + (k - 2) • X := by
      conv_lhs => rw [show k = 2 + (k - 2) by omega]
      rw [add_nsmul, two_nsmul]
    rw [this]; exact add_mem_add hy (nsmul_mem_nsmul' hx₀ _)
  rw [show y + ((k - 2) • x₀ - k • x₀) = (y + (k - 2) • x₀) - k • x₀ by abel]
  exact sub_mem_sub h1 (nsmul_mem_nsmul' hx₀ k)

lemma sub_subset_nsmul_sub {X : Finset G} {x₀ : G} (hx₀ : x₀ ∈ X) {k : ℕ} (hk : 1 ≤ k) :
    X - X ⊆ k • X - k • X := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.1 hz
  have h : ∀ c ∈ X, c + (k - 1) • x₀ ∈ k • X := fun c hc => by
    have : k • X = X + (k - 1) • X := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      exact succ_nsmul' X (k - 1)
    rw [this]; exact add_mem_add hc (nsmul_mem_nsmul' hx₀ _)
  rw [show a - b = (a + (k - 1) • x₀) - (b + (k - 1) • x₀) by abel]
  exact sub_mem_sub (h a ha) (h b hb)

/-- From `|k X - k X| ≤ C a` and `a ≤ |X|` to a bound on `k (X ∪ -X ∪ {0})`. -/
lemma card_nsmul_D_le (X : Finset G) (hX : X.Nonempty) (k : ℕ) (hk : 2 ≤ k) (C a : ℝ)
    (hC : (#(k • X - k • X) : ℝ) ≤ C * a) (ha : 0 < a) (haX : a ≤ #X) :
    (#(k • (X ∪ -X ∪ {0})) : ℝ) ≤ ((2 * C + 1) ^ k * C) * a := by
  obtain ⟨x₀, hx₀⟩ := hX
  set Y := X ∪ -X ∪ {0}
  have hXpos : (0 : ℝ) < #X := ha.trans_le haX
  have h1 := card_add_le_card_nsmul_sub hx₀ hk
  have h2 := card_le_card (sub_subset_nsmul_sub hx₀ (k := k) (by omega))
  have h3 := card_le_card_nsmul_sub hx₀ (k := k) (by omega)
  have hS : (#(X + X) : ℝ) ≤ C * a := le_trans (by exact_mod_cast h1) hC
  have hD : (#(X - X) : ℝ) ≤ C * a := le_trans (by exact_mod_cast h2) hC
  have hX' : (#X : ℝ) ≤ C * a := le_trans (by exact_mod_cast h3) hC
  have hC0 : 0 ≤ C := by
    by_contra h; rw [not_le] at h; nlinarith
  -- `|X + Y| ≤ |X + X| + |X - X| + |X|`
  have hXY : (#(X + Y) : ℝ) ≤ (2 * C + 1) * #X := by
    have e : X + Y = ((X + X) ∪ (X - X)) ∪ X := by
      have e0 : X + ({0} : Finset G) = X := add_zero X
      simp only [Y, add_union, ← sub_eq_add_neg, e0]
    have c1 := card_union_le ((X + X) ∪ (X - X)) X
    have c2 := card_union_le (X + X) (X - X)
    have : #(X + Y) ≤ #(X + X) + #(X - X) + #X := by rw [e]; omega
    have : (#(X + Y) : ℝ) ≤ #(X + X) + #(X - X) + #X := by exact_mod_cast this
    have : C * a ≤ C * #X := mul_le_mul_of_nonneg_left haX hC0
    nlinarith
  have hPR := pluennecke_ruzsa_inequality_nsmul_add ⟨x₀, hx₀⟩ Y k
  have hPR' : (#(k • Y) : ℝ) ≤ (#(X + Y) / #X : ℝ) ^ k * #X := by
    have := (NNRat.cast_le (K := ℝ)).2 hPR
    push_cast at this; simpa using this
  calc (#(k • Y) : ℝ) ≤ (#(X + Y) / #X : ℝ) ^ k * #X := hPR'
    _ ≤ ((2 * C + 1) * #X / #X) ^ k * (C * a) := by gcongr
    _ = (2 * C + 1) ^ k * (C * a) := by field_simp
    _ = ((2 * C + 1) ^ k * C) * a := by ring

end General

variable {p : ℕ} [Fact p.Prime]

lemma card_le_card_pow {M : Type*} [CommMonoid M] [DecidableEq M] (U : Finset M) (hU : U.Nonempty)
    (k : ℕ) (hk : 1 ≤ k) [IsCancelMul M] : #U ≤ #(U ^ k) := by
  obtain ⟨a, ha⟩ := hU
  have hsub : (U.image (a ^ (k - 1) * ·)) ⊆ U ^ k := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hz
    have : U ^ k = U ^ (k - 1) * U := by rw [← pow_succ]; congr 1; omega
    rw [this]; exact mul_mem_mul (pow_mem_pow ha) hb
  calc #U = #(U.image (a ^ (k - 1) * ·)) :=
        (card_image_of_injective _ (mul_right_injective _)).symm
    _ ≤ _ := card_le_card hsub

lemma ktBound_nonneg {K : ℝ} (hK : 0 ≤ K) (k : ℕ) : 0 ≤ ktBound K k := by
  unfold ktBound; have := iterBound_nonneg hK (k + 1); positivity

/-- **Theorem 11.2.10 of Chattopadhyay's thesis** (sum-product estimate over `F_p^4`), in an
explicit form and with `p^3` in place of `p^(7/3)`. Let `p ≥ 5`, `N ≥ 4`, `p ≤ N^((3/2)^J)`,
`K ≥ 1`, and let `A ⊆ (F_p^*)^4` be nonempty with `|A + A| ≤ K |A|` and `|A · A| ≤ K |A|`.
Suppose every `A₁ ⊆ A` with `|A| ≤ 2K |A₁|` has `|Π₁₂ A₁|, |Π₃₄ A₁| ≥ p N` and lies in no plane
of form (a) or (b). Then `p^3 ≤ C(K, J) |A|`, where `C(K, J) = (2 c + 1)^k c` with
`k = kOne J` and `c = ktBound K k`, a polynomial in `K` whose degree depends only on `J`. -/
theorem theorem_11_2_10 (hp : 5 ≤ p) (N : ℕ) (hN : 4 ≤ N) (J : ℕ)
    (hJ : (p : ℝ) ≤ (N : ℝ) ^ ((3 / 2 : ℝ) ^ J)) (K : ℝ) (hK : 1 ≤ K)
    (U : Finset (R4 p)ˣ) (hU : U.Nonempty)
    (hadd : (#(toR U + toR U) : ℝ) ≤ K * #U) (hmul : (#(U * U) : ℝ) ≤ K * #U)
    (hstruct : ∀ U₁ ⊆ U, (#U : ℝ) ≤ 2 * K * #U₁ →
      p * N ≤ #((toR U₁).image pr12) ∧ p * N ≤ #((toR U₁).image pr34) ∧
      (¬ ∃ c₁ c₂ : ZMod p, ∀ x ∈ toR U₁, x 2 = c₁ * x 0 ∧ x 3 = c₂ * x 1) ∧
      (¬ ∃ c₁ c₂ : ZMod p, ∀ x ∈ toR U₁, x 2 = c₂ * x 1 ∧ x 3 = c₁ * x 0)) :
    (p : ℝ) ^ 3 ≤ ((2 * ktBound K (kOne J) + 1) ^ kOne J * ktBound K (kOne J)) * #U := by
  set k := kOne J
  have hk : 2 ≤ k := by
    have := two_le_kTwo J
    unfold k kOne; nlinarith
  obtain ⟨U₁, hsub, hcard, hKT⟩ := katz_tao U hU K hK hadd hmul k (by omega)
  have hUpos : (0 : ℝ) < #U := by exact_mod_cast card_pos.2 hU
  have hU₁pos : (0 : ℝ) < #U₁ := by
    by_contra h; rw [not_lt] at h
    have : (#U₁ : ℝ) = 0 := le_antisymm h (by positivity)
    rw [this] at hcard; linarith
  have hU₁ : U₁.Nonempty := card_pos.1 (by exact_mod_cast hU₁pos)
  obtain ⟨h12, h34, hna, hnb⟩ := hstruct U₁ hsub hcard
  have hBu : ∀ x ∈ toR U₁, IsUnit x := fun x hx => by
    obtain ⟨u, -, rfl⟩ := mem_image.1 hx; exact u.isUnit
  have hL := lemma_11_2_26 hp (toR U₁) hBu (hU₁.image _) N hN J hJ h12 h34
  have hp3 : p ^ 3 ≤ #(SP (toR U₁) k) := by
    rcases hL with h | h | h
    · exact h
    · exact absurd h hna
    · exact absurd h hnb
  -- the upper bound from the Katz-Tao lemma
  set X := toR (U₁ ^ k)
  have hXne : X.Nonempty := (hU₁.pow).image _
  have hXlow : (#U₁ : ℝ) ≤ #X := by
    rw [card_toR]; exact_mod_cast card_le_card_pow U₁ hU₁ k (by omega)
  have hKT' : (#(k • X - k • X) : ℝ) ≤ ktBound K k * #U₁ := by
    simp only [X, ← toR_pow]; exact hKT
  have hD := card_nsmul_D_le X hXne k hk (ktBound K k) #U₁ hKT' hU₁pos hXlow
  have hSP : SP (toR U₁) k = k • (X ∪ -X ∪ {0}) := by
    simp only [SP, SPg, Dg, X, toR_pow]
  rw [← hSP] at hD
  have hc0 : 0 ≤ (2 * ktBound K k + 1) ^ k * ktBound K k := by
    have := ktBound_nonneg (by linarith : (0 : ℝ) ≤ K) k; positivity
  have hU₁U : (#U₁ : ℝ) ≤ #U := by exact_mod_cast card_le_card hsub
  calc (p : ℝ) ^ 3 ≤ #(SP (toR U₁) k) := by exact_mod_cast hp3
    _ ≤ ((2 * ktBound K k + 1) ^ k * ktBound K k) * #U₁ := hD
    _ ≤ ((2 * ktBound K k + 1) ^ k * ktBound K k) * #U := by gcongr

end SumProduct4
