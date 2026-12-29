/-
# The field-product extractor (Lemma C.26) and distinct advice (Step 1 of Theorem C.28)

The proof is the one of the paper: a second-moment computation, and one application of the
Cauchy–Schwarz inequality.
-/
import CnmcLean.Explicit.Extractor

open Finset

namespace Cnmc

namespace Explicit

variable {L K : Type*} [Field L] [Fintype L] [DecidableEq L] [AddGroup K] [Fintype K]
  [DecidableEq K]

/-- The fibres of an additive surjection have the same size. -/
lemma fiber_card (π : L →+ K) (hπ : Function.Surjective π) (z : K) :
    (univ.filter fun u => π u = z).card * Fintype.card K = Fintype.card L := by
  have h : ∀ z : K, (univ.filter fun u => π u = z).card = (univ.filter fun u => π u = 0).card := by
    intro z
    obtain ⟨u0, hu0⟩ := hπ z
    refine Finset.card_bij' (fun u _ => u - u0) (fun u _ => u + u0) ?_ ?_ ?_ ?_
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; rw [map_sub, hu, hu0, sub_self]
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; rw [map_add, hu, hu0, zero_add]
    · intro u _; simp
    · intro u _; simp
  have h1 : (univ : Finset L).card = ∑ z : K, (univ.filter fun u => π u = z).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h1
  rw [h1, Finset.sum_congr rfl fun z' _ => (h z').trans (h z).symm]
  simp [mul_comm]

/-- `Pr[π(xY) = z] - 1/|K|`. -/
noncomputable def ipDev (π : L →+ K) (q : L → ℝ) (x : L) (z : K) : ℝ :=
  (∑ y, if π (x * y) = z then q y else 0) - 1 / (Fintype.card K : ℝ)

/-- The second moment of the deviation. -/
lemma ip_second_moment (π : L →+ K) (hπ : Function.Surjective π) (q : L → ℝ)
    (hq : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) :
    ∑ x, ∑ z, ipDev π q x z ^ 2 ≤ Fintype.card L * ∑ y, q y ^ 2 := by
  have hK : (0 : ℝ) < Fintype.card K := by
    haveI : Nonempty K := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  have hL : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  -- expand the square for fixed `x`
  have h1 : ∀ x, ∑ z, ipDev π q x z ^ 2 =
      (∑ y, ∑ y', q y * q y' * if π (x * (y - y')) = 0 then (1 : ℝ) else 0) -
        1 / (Fintype.card K : ℝ) := by
    intro x
    have a1 : ∑ z, (∑ y, if π (x * y) = z then q y else 0) = 1 := by
      rw [Finset.sum_comm]; simpa using hq1
    have a2 : ∑ z, (∑ y, if π (x * y) = z then q y else 0) ^ 2 =
        ∑ y, ∑ y', q y * q y' * if π (x * (y - y')) = 0 then (1 : ℝ) else 0 := by
      simp_rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.sum_eq_single (π (x * y))]
      · rw [mul_sub, map_sub]
        by_cases h : π (x * y) = π (x * y')
        · simp [h]
        · rw [if_neg (fun h' : π (x * y') = π (x * y) => h h'.symm),
            if_neg (fun h' => h (sub_eq_zero.1 h'))]; simp
      · intro z _ hz; rw [if_neg (Ne.symm hz)]; simp
      · simp
    rw [← a2]
    simp only [ipDev, sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, a1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; ring
  -- sum over `x`
  have h2 : ∀ y y' : L, ∑ x, (if π (x * (y - y')) = 0 then (1 : ℝ) else 0) ≤
      Fintype.card L / Fintype.card K + if y = y' then (Fintype.card L : ℝ) else 0 := by
    intro y y'
    by_cases h : y = y'
    · subst h; simp; positivity
    · have hne : y - y' ≠ 0 := sub_ne_zero.2 h
      have : ∑ x, (if π (x * (y - y')) = 0 then (1 : ℝ) else 0) =
          ∑ u, (if π u = 0 then (1 : ℝ) else 0) :=
        Fintype.sum_equiv (Equiv.mulRight₀ _ hne) _ _ fun x => rfl
      rw [this, Finset.sum_boole, if_neg h, add_zero, le_div_iff₀ hK]
      exact_mod_cast (fiber_card π hπ 0).le
  simp_rw [h1]
  rw [Finset.sum_sub_distrib]
  have h3 : ∑ x : L, ∑ y, ∑ y', q y * q y' * (if π (x * (y - y')) = 0 then (1 : ℝ) else 0) =
      ∑ y, ∑ y', q y * q y' * ∑ x, (if π (x * (y - y')) = 0 then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y' _ => (Finset.mul_sum _ _ _).symm
  have h4 : ∑ y, ∑ y', q y * q y' * ∑ x, (if π (x * (y - y')) = 0 then (1 : ℝ) else 0) ≤
      ∑ y, ∑ y', q y * q y' *
        (Fintype.card L / Fintype.card K + if y = y' then (Fintype.card L : ℝ) else 0) :=
    Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ =>
      mul_le_mul_of_nonneg_left (h2 y y') (mul_nonneg (hq y) (hq y'))
  have h5 : ∑ y, ∑ y', q y * q y' *
        (Fintype.card L / Fintype.card K + if y = y' then (Fintype.card L : ℝ) else 0) =
      Fintype.card L / Fintype.card K + Fintype.card L * ∑ y, q y ^ 2 := by
    have : ∀ y, ∑ y', q y * q y' *
        (Fintype.card L / Fintype.card K + if y = y' then (Fintype.card L : ℝ) else 0) =
        q y * (Fintype.card L / Fintype.card K) + Fintype.card L * q y ^ 2 := by
      intro y
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq1]
      simp; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq1, ← Finset.mul_sum, one_mul]
  rw [h3]
  have h6 : ∑ _x : L, 1 / (Fintype.card K : ℝ) = Fintype.card L / Fintype.card K := by
    simp [div_eq_mul_inv]
  rw [h6]; linarith

/-- Lemma C.26: if the point masses of `p` and `q` are at most `s` and `t`, then
`Σ_x p(x) Σ_z |Pr[π(xY) = z] - 1/|K||`, which is twice the statistical distance of
`(π(XY), X)` from `(U, X)`, is at most `√(|K|·|L|·s·t)`. -/
theorem field_product (π : L →+ K) (hπ : Function.Surjective π) (p q : L → ℝ) {s t : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (hp1 : ∑ x, p x = 1) (hq1 : ∑ y, q y = 1)
    (hs : ∀ x, p x ≤ s) (ht : ∀ y, q y ≤ t) :
    (∑ x, p x * ∑ z, |ipDev π q x z|) ^ 2 ≤ Fintype.card K * Fintype.card L * s * t := by
  have hs0 : 0 ≤ s := (hp 0).trans (hs 0)
  have e : ∑ x, p x * ∑ z, |ipDev π q x z| = ∑ w : L × K, p w.1 * |ipDev π q w.1 w.2| := by
    rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
  have sq_sum_le : ∀ (f : L → ℝ) (c : ℝ), (∀ x, 0 ≤ f x) → ∑ x, f x = 1 → (∀ x, f x ≤ c) →
      ∑ x, f x ^ 2 ≤ c := by
    intro f c h0 h1 hc
    calc ∑ x, f x ^ 2 ≤ ∑ x, c * f x := Finset.sum_le_sum fun x _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hc x) (h0 x)
      _ = c := by rw [← Finset.mul_sum, h1, mul_one]
  have a1 : ∑ w : L × K, p w.1 ^ 2 ≤ Fintype.card K * s := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sq_sum_le p s hp hp1 hs) (Nat.cast_nonneg _)
  have a2 : ∑ w : L × K, |ipDev π q w.1 w.2| ^ 2 ≤ Fintype.card L * t := by
    simp_rw [sq_abs]
    rw [Fintype.sum_prod_type]
    exact (ip_second_moment π hπ q hq hq1).trans
      (mul_le_mul_of_nonneg_left (sq_sum_le q t hq hq1 ht) (Nat.cast_nonneg _))
  rw [e]
  calc _ ≤ (∑ w : L × K, p w.1 ^ 2) * ∑ w : L × K, |ipDev π q w.1 w.2| ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (Fintype.card K * s) * (Fintype.card L * t) :=
        mul_le_mul a1 a2 (Finset.sum_nonneg fun w _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- Step 1 of Theorem C.28: `π(X₁Y₁)` hits a set of at most `D` points, which depends only on `X`,
with probability at most `D/|K| + B`, where `B² ≥ |K||L|st`. -/
lemma field_product_hit {Q : Type*} [Fintype Q] (π : L →+ K) (hπ : Function.Surjective π)
    (p q : Q → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (hp1 : ∑ x, p x = 1)
    (hq1 : ∑ y, q y = 1) (x1 y1 : Q → L) {s t B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ l, (∑ x, if x1 x = l then p x else 0) ≤ s)
    (ht : ∀ l, (∑ y, if y1 y = l then q y else 0) ≤ t)
    (hBs : Fintype.card K * Fintype.card L * s * t ≤ B ^ 2) (Rt : Q → Finset K) {D : ℕ}
    (hR : ∀ x, (Rt x).card ≤ D) :
    ∑ x, ∑ y, p x * q y * (if π (x1 x * y1 y) ∈ Rt x then (1 : ℝ) else 0) ≤
      D / Fintype.card K + B := by
  let p1 : L → ℝ := fun l => ∑ x, if x1 x = l then p x else 0
  let q1 : L → ℝ := fun l => ∑ y, if y1 y = l then q y else 0
  have hp10 : ∀ l, 0 ≤ p1 l := fun l =>
    Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hp]
  have hq10 : ∀ l, 0 ≤ q1 l := fun l =>
    Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hq]
  have hp11 : ∑ l, p1 l = 1 := by simp only [p1]; rw [Finset.sum_comm]; simpa using hp1
  have hq11 : ∑ l, q1 l = 1 := by simp only [q1]; rw [Finset.sum_comm]; simpa using hq1
  have hfp : ∑ x, p1 x * ∑ z, |ipDev π q1 x z| ≤ B :=
    abs_le_of_sq_le_sq' ((field_product π hπ p1 q1 hp10 hq10 hp11 hq11 hs ht).trans hBs) hB |>.2
  have h1 : ∀ x, ∑ y, q y * (if π (x1 x * y1 y) ∈ Rt x then (1 : ℝ) else 0) ≤
      D / Fintype.card K + ∑ z, |ipDev π q1 (x1 x) z| := by
    intro x
    have e : ∑ y, q y * (if π (x1 x * y1 y) ∈ Rt x then (1 : ℝ) else 0) =
        ∑ z ∈ Rt x, (ipDev π q1 (x1 x) z + 1 / (Fintype.card K : ℝ)) := by
      have e1 : ∀ z, ipDev π q1 (x1 x) z + 1 / (Fintype.card K : ℝ) =
          ∑ y, if π (x1 x * y1 y) = z then q y else 0 := by
        intro z
        simp only [ipDev, sub_add_cancel, q1]
        have : ∀ l, (if π (x1 x * l) = z then ∑ y, (if y1 y = l then q y else 0) else 0) =
            ∑ y, if y1 y = l then (if π (x1 x * y1 y) = z then q y else 0) else 0 := by
          intro l
          split_ifs with h
          · refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : y1 y = l
            · rw [if_pos hy, if_pos hy, if_pos (hy ▸ h)]
            · rw [if_neg hy, if_neg hy]
          · symm; refine Finset.sum_eq_zero fun y _ => ?_
            by_cases hy : y1 y = l
            · rw [if_pos hy, if_neg (hy ▸ h)]
            · rw [if_neg hy]
        rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_ite_eq]; simp
      simp_rw [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp
    rw [e, Finset.sum_add_distrib, add_comm]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      gcongr
      exact_mod_cast hR x
    · calc _ ≤ ∑ z ∈ Rt x, |ipDev π q1 (x1 x) z| := Finset.sum_le_sum fun z _ => le_abs_self _
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun z _ _ => abs_nonneg _
  calc _ = ∑ x, p x * ∑ y, q y * (if π (x1 x * y1 y) ∈ Rt x then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, p x * (D / Fintype.card K + ∑ z, |ipDev π q1 (x1 x) z|) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (hp x)
    _ = D / Fintype.card K + ∑ x, p x * ∑ z, |ipDev π q1 (x1 x) z| := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]
    _ ≤ _ := by
        have : ∑ x, p x * ∑ z, |ipDev π q1 (x1 x) z| = ∑ l, p1 l * ∑ z, |ipDev π q1 l z| := by
          simp only [p1]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => by simp [ite_mul]
        rw [this]; linarith

end Explicit

end Cnmc
