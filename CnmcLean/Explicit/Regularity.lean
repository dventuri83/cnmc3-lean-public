/-
# Non-malleable filters are regular on Latin boxes (App. C.4)

Lemma C.14 (translation identity) and Theorem C.15. Lemma C.14 is stated for
real-valued functions `Φ`, which is the case that Theorem C.15 needs.
-/
import CnmcLean.Explicit.Extractor

open Finset

namespace Cnmc

namespace Explicit

lemma abs_mul_le_one' {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb

section Transl

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H]

/-- `𝒳_g = B₁ ∩ B₁ g⁻¹`. -/
def Xg (B : Finset H) (g : H) : Finset H := B.filter (fun x => x * g ∈ B)

/-- `𝒴_g = B₂ ∩ g B₂`. -/
def Yg (B : Finset H) (g : H) : Finset H := B.filter (fun y => g⁻¹ * y ∈ B)

lemma sum_card_Xg (B : Finset H) : ∑ g, ((Xg B g).card : ℝ) = (B.card : ℝ) ^ 2 := by
  have : ∑ g, (Xg B g).card = B.card ^ 2 := by
    simp only [Xg, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ x ∈ B, ∑ g, (if x * g ∈ B then 1 else 0) = B.card := by
      intro x _
      exact (Fintype.sum_equiv (Equiv.mulLeft x) _ (fun z => if z ∈ B then 1 else 0)
        (fun g => rfl)).trans (by simp)
    rw [Finset.sum_congr rfl this]; simp [sq]
  exact_mod_cast this

lemma sum_card_Yg (B : Finset H) : ∑ g, ((Yg B g).card : ℝ) = (B.card : ℝ) ^ 2 := by
  have : ∑ g, (Yg B g).card = B.card ^ 2 := by
    simp only [Yg, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ x ∈ B, ∑ g : H, (if g⁻¹ * x ∈ B then 1 else 0) = B.card := by
      intro x _
      exact (Fintype.sum_equiv ((Equiv.inv H).trans (Equiv.mulRight x)) _
        (fun z => if z ∈ B then 1 else 0) (fun g => rfl)).trans (by simp)
    rw [Finset.sum_congr rfl this]; simp [sq]
  exact_mod_cast this

/-- Lemma C.14 (translation identity), for real-valued `Φ`. -/
lemma translation (Φ : H → H → ℝ) (B₁ B₂ B₃ : Finset H) :
    (∑ x ∈ B₁, ∑ y ∈ B₂, if x * y ∈ B₃ then Φ x y else 0) ^ 2 ≤
      B₃.card * ∑ g, ∑ x ∈ Xg B₁ g, ∑ y ∈ Yg B₂ g, Φ x y * Φ (x * g) (g⁻¹ * y) := by
  set s : H → ℝ := fun z => ∑ x ∈ B₁, if x⁻¹ * z ∈ B₂ then Φ x (x⁻¹ * z) else 0
  have h1 : (∑ x ∈ B₁, ∑ y ∈ B₂, if x * y ∈ B₃ then Φ x y else 0) = ∑ z ∈ B₃, s z := by
    simp only [s]
    rw [Finset.sum_comm (s := B₃)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun y _ => x * y) (fun z _ => x⁻¹ * z) ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual
  have h2 : ∑ z, s z ^ 2 =
      ∑ g, ∑ x ∈ Xg B₁ g, ∑ y ∈ Yg B₂ g, Φ x y * Φ (x * g) (g⁻¹ * y) := by
    set T : H → H → H → ℝ := fun x g y =>
      if x ∈ B₁ ∧ x * g ∈ B₁ ∧ y ∈ B₂ ∧ g⁻¹ * y ∈ B₂ then Φ x y * Φ (x * g) (g⁻¹ * y) else 0
    have l : ∀ z, s z ^ 2 = ∑ x, ∑ g, T x g (x⁻¹ * z) := by
      intro z
      have : s z = ∑ x, if x ∈ B₁ ∧ x⁻¹ * z ∈ B₂ then Φ x (x⁻¹ * z) else 0 := by
        simp only [s, ite_and]; rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [this, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Fintype.sum_equiv (Equiv.mulLeft x) (fun g => _) _ (fun g => rfl)]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [T, Equiv.coe_mulLeft, mul_inv_rev, mul_assoc, ite_and]
      split_ifs <;> simp_all
    have r : ∀ g, ∑ x ∈ Xg B₁ g, ∑ y ∈ Yg B₂ g, Φ x y * Φ (x * g) (g⁻¹ * y) =
        ∑ x, ∑ y, T x g y := by
      intro g
      simp only [Xg, Yg, Finset.sum_filter, T, ite_and]
      rw [← Finset.sum_subset (Finset.subset_univ B₁)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        by_cases h : x * g ∈ B₁
        · simp only [hx, h, ite_true]
          rw [← Finset.sum_subset (Finset.subset_univ B₂)]
          · exact Finset.sum_congr rfl fun y hy => by simp [hy]
          · intro y _ hy; simp [hy]
        · simp [h]
      · intro x _ hx; simp [hx]
    simp_rw [l, r]
    rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ) (f := fun g x => ∑ y, T x g y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ (fun z => rfl)
  rw [h1, ← h2]
  calc (∑ z ∈ B₃, s z) ^ 2 ≤ B₃.card * ∑ z ∈ B₃, s z ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ B₃.card * ∑ z, s z ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _

end Transl

variable {Q O H : Type*} [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O]
  [Group H] [Fintype H] [DecidableEq H]

/-- Theorem C.15 (non-malleable filters are regular on Latin boxes), in group notation: the box
is `ι(B₁) × ι(B₂) × ι(B₃)`. -/
theorem regular_latin [Nontrivial Q] (ι : H → Q) (hι : Function.Injective ι)
    {Ext : Q → Q → O} {k ε : ℝ} (hε : 0 ≤ ε) (hE : IsNMExt Ext k ε)
    (ψ : O → ℝ) (hψ : ∀ a, |ψ a| ≤ 1) (hψ0 : ∑ a, ψ a = 0) (B₁ B₂ B₃ : Finset H) :
    (∑ x ∈ B₁, ∑ y ∈ B₂, if x * y ∈ B₃ then ψ (Ext (ι x) (ι y)) else 0) ^ 2 ≤
      (B₁.card * B₂.card * B₃.card : ℝ) +
        2 * ε * (B₁.card * B₂.card * B₃.card) * Fintype.card H +
        2 * 2 ^ k * (Fintype.card H : ℝ) ^ 3 := by
  set Φ : H → H → ℝ := fun x y => ψ (Ext (ι x) (ι y))
  set I : H → ℝ := fun g => ∑ x ∈ Xg B₁ g, ∑ y ∈ Yg B₂ g, Φ x y * Φ (x * g) (g⁻¹ * y)
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have triv : ∀ g, |I g| ≤ (Xg B₁ g).card * (Yg B₂ g).card := by
    intro g
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ x ∈ Xg B₁ g, |∑ y ∈ Yg B₂ g, Φ x y * Φ (x * g) (g⁻¹ * y)| ≤ (Yg B₂ g).card := by
      intro x _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ y ∈ Yg B₂ g, |Φ x y * Φ (x * g) (g⁻¹ * y)| ≤ 1 := by
        intro y _
        exact abs_mul_le_one' (hψ _) (hψ _)
      simpa using Finset.sum_le_sum this
    simpa using Finset.sum_le_sum this
  -- `g ≠ 1`, both sets large
  have large : ∀ g, g ≠ 1 → (2 : ℝ) ^ k ≤ (Xg B₁ g).card → (2 : ℝ) ^ k ≤ (Yg B₂ g).card →
      |I g| ≤ 2 * ε * ((Xg B₁ g).card * (Yg B₂ g).card) := by
    intro g hg hX hY
    have hinv : ∀ x : H, Function.invFun ι (ι x) = x := Function.leftInverse_invFun hι
    have key := hE.count (A := (Xg B₁ g).image ι) (C := (Yg B₂ g).image ι)
      (by rwa [Finset.card_image_of_injective _ hι])
      (by rwa [Finset.card_image_of_injective _ hι])
      (g := fun s => ι (Function.invFun ι s * g)) (h := fun s => ι (g⁻¹ * Function.invFun ι s))
      (Or.inl (by
        intro s hs
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
        simp only [hinv]
        intro h
        exact hg (by simpa using hι h)))
      (fun a b => ψ a * ψ b) (fun a b => by
        exact abs_mul_le_one' (hψ _) (hψ _))
    have z : ∑ a, ∑ x ∈ (Xg B₁ g).image ι, ∑ y ∈ (Yg B₂ g).image ι,
        ψ a * ψ (Ext (ι (Function.invFun ι x * g)) (ι (g⁻¹ * Function.invFun ι y))) = 0 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, hψ0, zero_mul]
    rw [z, mul_zero, sub_zero, Finset.card_image_of_injective _ hι,
      Finset.card_image_of_injective _ hι, Finset.sum_image fun _ _ _ _ h => hι h] at key
    simp only [Finset.sum_image fun _ _ _ _ h => hι h, hinv] at key
    exact key
  have hX2 : ∀ g, ((Xg B₁ g).card : ℝ) ≤ B₁.card := fun g => by
    exact_mod_cast Finset.card_filter_le _ _
  have hY2 : ∀ g, ((Yg B₂ g).card : ℝ) ≤ B₂.card := fun g => by
    exact_mod_cast Finset.card_filter_le _ _
  have each : ∀ g, I g ≤ (if g = 1 then (B₁.card * B₂.card : ℝ) else 0) +
      2 * ε * ((Xg B₁ g).card * B₂.card) + 2 ^ k * (Yg B₂ g).card + 2 ^ k * (Xg B₁ g).card := by
    intro g
    have hx := hX2 g
    have hy := hY2 g
    have x0 : (0 : ℝ) ≤ (Xg B₁ g).card := Nat.cast_nonneg _
    have y0 : (0 : ℝ) ≤ (Yg B₂ g).card := Nat.cast_nonneg _
    have t1 : 0 ≤ 2 * ε * ((Xg B₁ g).card * B₂.card) := by positivity
    have t2 : 0 ≤ 2 ^ k * ((Yg B₂ g).card : ℝ) := by positivity
    have t3 : 0 ≤ 2 ^ k * ((Xg B₁ g).card : ℝ) := by positivity
    have t := (le_abs_self _).trans (triv g)
    by_cases hg : g = 1
    · rw [ite_eq_left hg]
      have := mul_le_mul hx hy y0 (Nat.cast_nonneg _)
      linarith
    rw [ite_eq_right hg]
    by_cases hXs : (2 : ℝ) ^ k ≤ (Xg B₁ g).card
    · by_cases hYs : (2 : ℝ) ^ k ≤ (Yg B₂ g).card
      · have := (le_abs_self _).trans (large g hg hXs hYs)
        have : 2 * ε * (((Xg B₁ g).card : ℝ) * (Yg B₂ g).card) ≤
          2 * ε * ((Xg B₁ g).card * B₂.card) := by gcongr
        linarith
      · push Not at hYs
        have := mul_le_mul_of_nonneg_left hYs.le x0
        linarith
    · push Not at hXs
      have := mul_le_mul_of_nonneg_right hXs.le y0
      linarith
  have hsum : ∑ g, I g ≤ B₁.card * B₂.card + 2 * ε * ((B₁.card : ℝ) ^ 2 * B₂.card) +
      2 ^ k * (B₂.card : ℝ) ^ 2 + 2 ^ k * (B₁.card : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun g _ => each g).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_card_Xg,
      sum_card_Yg, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have c1 : (B₁.card : ℝ) ≤ Fintype.card H := by exact_mod_cast Finset.card_le_univ _
  have c2 : (B₂.card : ℝ) ≤ Fintype.card H := by exact_mod_cast Finset.card_le_univ _
  have c3 : (B₃.card : ℝ) ≤ Fintype.card H := by exact_mod_cast Finset.card_le_univ _
  have p1 : (0 : ℝ) ≤ B₁.card := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ B₂.card := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ B₃.card := Nat.cast_nonneg _
  calc _ ≤ (B₃.card : ℝ) * ∑ g, I g := translation Φ B₁ B₂ B₃
    _ ≤ B₃.card * (B₁.card * B₂.card + 2 * ε * ((B₁.card : ℝ) ^ 2 * B₂.card) +
      2 ^ k * (B₂.card : ℝ) ^ 2 + 2 ^ k * (B₁.card : ℝ) ^ 2) := by gcongr
    _ = B₁.card * B₂.card * B₃.card + 2 * ε * (B₁.card * B₂.card * B₃.card) * B₁.card +
      (2 ^ k * (B₃.card * (B₂.card : ℝ) ^ 2) + 2 ^ k * (B₃.card * (B₁.card : ℝ) ^ 2)) := by ring
    _ ≤ B₁.card * B₂.card * B₃.card + 2 * ε * (B₁.card * B₂.card * B₃.card) * Fintype.card H +
      (2 ^ k * (Fintype.card H * (Fintype.card H : ℝ) ^ 2) +
        2 ^ k * (Fintype.card H * (Fintype.card H : ℝ) ^ 2)) := by gcongr
    _ = _ := by ring

end Explicit

end Cnmc
