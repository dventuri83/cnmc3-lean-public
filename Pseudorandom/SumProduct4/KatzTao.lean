/-
Part of the proof of (L1). Bourgain (2005), Lemma 4, which is Lemma 11.2.27 of
Chattopadhyay's thesis (2016): a Katz-Tao type lemma in a commutative ring, for a set of units.
We follow Bourgain's proof (p. 483-484) step by step.
-/
import Mathlib
import Pseudorandom.SumProduct4.Covering

open Finset
open scoped Pointwise Combinatorics.Additive

namespace SumProduct4

section Group
variable {G : Type*} [CommGroup G] [DecidableEq G]
lemma card_smul_inter_eq (A : Finset G) (x y : G) :
    #(x • A ∩ y • A) = ∑ a ∈ A, ∑ b ∈ A, if x * a = y * b then 1 else 0 := by
  have h1 : x • A ∩ y • A = (A.filter (fun a => x * a ∈ y • A)).image (x * ·) := by
    ext z; simp only [mem_inter, mem_smul_finset, smul_eq_mul, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hb⟩; exact ⟨a, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hb⟩
  rw [h1, card_image_of_injective _ (mul_right_injective x), card_filter]
  refine sum_congr rfl fun a _ => ?_
  have : ∀ b, (x * a = y * b) ↔ (y⁻¹ * (x * a) = b) := fun b => by
    rw [inv_mul_eq_iff_eq_mul]
  have h2 : (x * a ∈ y • A) ↔ (y⁻¹ * (x * a) ∈ A) := by
    rw [← inv_smul_mem_iff, smul_eq_mul]
  simp_rw [this, sum_ite_eq, h2]

lemma mulEnergy_eq_sum_inter (A : Finset G) :
    Eₘ[A, A] = ∑ x ∈ A, ∑ y ∈ A, #(x • A ∩ y • A) := by
  simp_rw [card_smul_inter_eq]
  rw [mulEnergy, card_filter]
  simp only [Finset.sum_product]

lemma exists_center (A : Finset G) (hA : A.Nonempty) :
    ∃ c ∈ A, #A ^ 3 ≤ #(A * A) * ∑ x ∈ A, #(x • A ∩ c • A) := by
  obtain ⟨c, hc, hmax⟩ := exists_max_image A (fun c => ∑ x ∈ A, #(x • A ∩ c • A)) hA
  refine ⟨c, hc, ?_⟩
  have h1 := le_card_mul_mul_mulEnergy A A
  rw [mulEnergy_eq_sum_inter, sum_comm] at h1
  have h2 : ∑ y ∈ A, ∑ x ∈ A, #(x • A ∩ y • A) ≤ #A * ∑ x ∈ A, #(x • A ∩ c • A) := by
    calc _ ≤ ∑ _y ∈ A, ∑ x ∈ A, #(x • A ∩ c • A) := sum_le_sum fun y hy => hmax y hy
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hpos : 0 < #A := card_pos.2 hA
  have : #A * #A ^ 3 ≤ #A * (#(A * A) * ∑ x ∈ A, #(x • A ∩ c • A)) := by
    calc #A * #A ^ 3 = #A ^ 2 * #A ^ 2 := by ring
      _ ≤ _ := h1.trans (Nat.mul_le_mul_left _ h2)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this hpos

/-- Bourgain's set `A₁` (display (2.27)) has size at least `|A| / (2K)`. -/
lemma card_good_ge (A : Finset G) (c : G) (K : ℝ) (hK : 0 < K)
    (h : (#A : ℝ) ^ 3 ≤ K * #A * ∑ x ∈ A, (#(x • A ∩ c • A) : ℝ)) :
    (#A : ℝ) ≤ 2 * K * #(A.filter fun x => (#A : ℝ) ≤ 2 * K * #(x • A ∩ c • A)) := by
  set A₁ := A.filter fun x => (#A : ℝ) ≤ 2 * K * #(x • A ∩ c • A)
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp; positivity
  have hApos : (0 : ℝ) < #A := by exact_mod_cast card_pos.2 hA
  have hle : ∀ x ∈ A, (#(x • A ∩ c • A) : ℝ) ≤ #A := fun x _ => by
    exact_mod_cast (card_le_card inter_subset_left).trans (card_smul_finset x A).le
  have hsplit := sum_filter_add_sum_filter_not A
    (fun x => (#A : ℝ) ≤ 2 * K * #(x • A ∩ c • A)) (fun x => (#(x • A ∩ c • A) : ℝ))
  have hin : ∑ x ∈ A₁, (#(x • A ∩ c • A) : ℝ) ≤ #A₁ * #A := by
    calc _ ≤ ∑ _x ∈ A₁, (#A : ℝ) := sum_le_sum fun x hx => hle x (mem_filter.1 hx).1
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hout : ∑ x ∈ A.filter (fun x => ¬ (#A : ℝ) ≤ 2 * K * #(x • A ∩ c • A)),
      (#(x • A ∩ c • A) : ℝ) ≤ #A * (#A / (2 * K)) := by
    calc _ ≤ ∑ _x ∈ A.filter (fun x => ¬ (#A : ℝ) ≤ 2 * K * #(x • A ∩ c • A)),
          (#A / (2 * K) : ℝ) := sum_le_sum fun x hx => by
            have := (mem_filter.1 hx).2
            rw [le_div_iff₀ (by positivity)]; linarith
      _ ≤ #A * (#A / (2 * K)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)
  have hsum : (#A : ℝ) ^ 2 / K ≤ ∑ x ∈ A, (#(x • A ∩ c • A) : ℝ) := by
    rw [div_le_iff₀ hK]; nlinarith
  have key : (#A : ℝ) * (#A / (2 * K)) ≤ #A₁ * #A := by
    have e : (#A : ℝ) ^ 2 / K = 2 * (#A * (#A / (2 * K))) := by field_simp
    linarith
  have : (#A : ℝ) / (2 * K) ≤ #A₁ := by nlinarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at this

end Group

section Ring
variable {R : Type*} [CommRing R] [DecidableEq R]

/-- The set of a finite set of units, as a subset of the ring. -/
abbrev toR (A : Finset Rˣ) : Finset R := A.image ((↑) : Rˣ → R)

lemma card_toR (A : Finset Rˣ) : #(toR A) = #A := card_image_of_injective _ Units.val_injective

lemma smul_toR (x : Rˣ) (A : Finset Rˣ) : x • toR A = toR (x • A) := by
  ext z; simp [mem_smul_finset, Units.smul_def]

lemma card_smul_toR_inter (x y : Rˣ) (A : Finset Rˣ) :
    #(x • toR A ∩ y • toR A) = #(x • A ∩ y • A) := by
  rw [smul_toR, smul_toR, ← image_inter _ _ Units.val_injective,
    card_image_of_injective _ Units.val_injective]

lemma card_smul_add_smul (z x y : Rˣ) (V : Finset R) :
    #((z * x) • V + (z * y) • V) = #(x • V + y • V) := by
  rw [mul_smul, mul_smul, ← smul_add, card_smul_finset]

lemma smul_finset_sub' (y : Rˣ) (V : Finset R) : y • V - y • V = y • (V - V) := by
  ext z
  simp only [mem_sub, mem_smul_finset]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, smul_sub y a b⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨y • a, ⟨a, ha, rfl⟩, y • b, ⟨b, hb, rfl⟩, (smul_sub y a b).symm⟩

lemma card_sub_toR_le (A : Finset Rˣ) (K : ℝ) (hK : 0 ≤ K) (hadd : (#(toR A + toR A) : ℝ) ≤ K * #A) :
    (#(toR A - toR A) : ℝ) ≤ K ^ 2 * #A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hV : (toR A).Nonempty := hA.image _
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hV (toR A) 1 1
  simp only [one_nsmul] at h
  have h' : (#(toR A - toR A) : ℝ) ≤ (#(toR A + toR A) / #(toR A) : ℝ) ^ 2 * #(toR A) := by
    have := (NNRat.cast_le (K := ℝ)).2 h
    push_cast at this
    simpa using this
  rw [card_toR] at h'
  have hApos : (0 : ℝ) < #A := by exact_mod_cast card_pos.2 hA
  calc _ ≤ _ := h'
    _ ≤ (K * #A / #A) ^ 2 * #A := by gcongr
    _ = K ^ 2 * #A := by field_simp

/-- One step of the iteration in Bourgain (2005), (2.28)-(2.29). -/
lemma step (A : Finset Rˣ) (K F : ℝ) (hK : 0 < K) (hF : 0 ≤ F)
    (hadd : (#(toR A + toR A) : ℝ) ≤ K * #A)
    (c x₁ x₂ u₁ u₂ : Rˣ)
    (hx₁ : (#A : ℝ) ≤ 2 * K * #(x₁ • A ∩ c • A)) (hx₂ : (#A : ℝ) ≤ 2 * K * #(x₂ • A ∩ c • A))
    (hu : (#(u₁ • toR A + u₂ • toR A) : ℝ) ≤ F * #A) :
    (#((u₁ * x₁) • toR A + (u₂ * x₂) • toR A) : ℝ) ≤ 8 * K ^ 6 * (K + F) * #A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hApos : (0 : ℝ) < #A := by exact_mod_cast card_pos.2 hA
  set V := toR A
  set A₃ := (u₁ * c) • V ∪ (u₂ * c) • V
  set C₁ := (u₁ * x₁) • V ∩ A₃
  set C₂ := (u₂ * x₂) • V ∩ A₃
  have hcov := card_add_mul_card_inter_mul_card_inter_le
    ((u₁ * x₁) • V) ((u₂ * x₂) • V) A₃
  -- the intersections are large
  have hC₁ : (#A : ℝ) ≤ 2 * K * #C₁ := by
    refine hx₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : #(x₁ • A ∩ c • A) = #((u₁ * x₁) • V ∩ (u₁ * c) • V) := by
      rw [mul_smul, mul_smul, ← smul_finset_inter, card_smul_finset, card_smul_toR_inter]
    rw [this]; exact_mod_cast card_le_card (inter_subset_inter_left subset_union_left)
  have hC₂ : (#A : ℝ) ≤ 2 * K * #C₂ := by
    refine hx₂.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : #(x₂ • A ∩ c • A) = #((u₂ * x₂) • V ∩ (u₂ * c) • V) := by
      rw [mul_smul, mul_smul, ← smul_finset_inter, card_smul_finset, card_smul_toR_inter]
    rw [this]; exact_mod_cast card_le_card (inter_subset_inter_left subset_union_right)
  -- the differences are small
  have hsub : ∀ y : Rˣ, (#(y • V - y • V) : ℝ) ≤ K ^ 2 * #A := fun y => by
    rw [smul_finset_sub', card_smul_finset]; exact card_sub_toR_le A K hK.le hadd
  -- the sumset of A₃ is small
  have hA₃ : (#(A₃ + A₃) : ℝ) ≤ 2 * (K + F) * #A := by
    have hVV : ∀ y : Rˣ, (#(y • V + y • V) : ℝ) ≤ K * #A := fun y => by
      rw [← smul_add, card_smul_finset]; exact hadd
    have h12 : (#((u₁ * c) • V + (u₂ * c) • V) : ℝ) ≤ F * #A := by
      rw [mul_comm u₁, mul_comm u₂, card_smul_add_smul]; exact hu
    have h21 : (#((u₂ * c) • V + (u₁ * c) • V) : ℝ) ≤ F * #A := by rw [add_comm]; exact h12
    have h11 := hVV (u₁ * c)
    have h22 := hVV (u₂ * c)
    simp only [A₃, union_add, add_union]
    have u2 := card_union_le ((u₁ * c) • V + (u₁ * c) • V) ((u₂ * c) • V + (u₁ * c) • V)
    have u3 := card_union_le ((u₁ * c) • V + (u₂ * c) • V) ((u₂ * c) • V + (u₂ * c) • V)
    have u1 := card_union_le (((u₁ * c) • V + (u₁ * c) • V) ∪ ((u₂ * c) • V + (u₁ * c) • V)) (((u₁ * c) • V + (u₂ * c) • V) ∪ ((u₂ * c) • V + (u₂ * c) • V))
    have r1 : (#((((u₁ * c) • V + (u₁ * c) • V) ∪ ((u₂ * c) • V + (u₁ * c) • V)) ∪ (((u₁ * c) • V + (u₂ * c) • V) ∪ ((u₂ * c) • V + (u₂ * c) • V))) : ℝ) ≤
        #((u₁ * c) • V + (u₁ * c) • V) + #((u₂ * c) • V + (u₁ * c) • V) + (#((u₁ * c) • V + (u₂ * c) • V) + #((u₂ * c) • V + (u₂ * c) • V)) := by
      exact_mod_cast u1.trans (Nat.add_le_add u2 u3)
    linarith
  have hcov' : (#((u₁ * x₁) • V + (u₂ * x₂) • V) : ℝ) * #C₁ * #C₂ ≤
      #((u₁ * x₁) • V - (u₁ * x₁) • V) * #((u₂ * x₂) • V - (u₂ * x₂) • V) * #(A₃ + A₃) := by
    exact_mod_cast hcov
  set S := (#((u₁ * x₁) • V + (u₂ * x₂) • V) : ℝ)
  have hS : 0 ≤ S := by positivity
  have hprod : S * (#A / (2 * K)) * (#A / (2 * K)) ≤ S * #C₁ * #C₂ := by
    have h1 : (#A : ℝ) / (2 * K) ≤ #C₁ := by rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : (#A : ℝ) / (2 * K) ≤ #C₂ := by rw [div_le_iff₀ (by positivity)]; linarith
    gcongr
  have hrhs : (#((u₁ * x₁) • V - (u₁ * x₁) • V) : ℝ) * #((u₂ * x₂) • V - (u₂ * x₂) • V) *
      #(A₃ + A₃) ≤ (K ^ 2 * #A) * (K ^ 2 * #A) * (2 * (K + F) * #A) := by
    gcongr
    exacts [hsub _, hsub _]
  have key : S * (#A / (2 * K)) * (#A / (2 * K)) ≤ (K ^ 2 * #A) * (K ^ 2 * #A) * (2 * (K + F) * #A) :=
    hprod.trans (hcov'.trans hrhs)
  have e : S * (#A / (2 * K)) * (#A / (2 * K)) = (S / (4 * K ^ 2)) * (#A * #A) := by
    field_simp; ring
  have e2 : (K ^ 2 * #A) * (K ^ 2 * #A) * (2 * (K + F) * #A) =
      (2 * K ^ 4 * (K + F) * #A) * (#A * #A) := by ring
  rw [e, e2] at key
  have key2 := le_of_mul_le_mul_right key (by positivity)
  rw [div_le_iff₀ (by positivity)] at key2
  linarith

/-- The constants of the iteration (2.28)-(2.30). -/
noncomputable def iterBound (K : ℝ) : ℕ → ℝ
  | 0 => K
  | j + 1 => 8 * K ^ 6 * (K + iterBound K j)

lemma iterBound_nonneg {K : ℝ} (hK : 0 ≤ K) : ∀ j, 0 ≤ iterBound K j
  | 0 => hK
  | j + 1 => by simp only [iterBound]; have := iterBound_nonneg hK j; positivity

/-- Bourgain (2005), (2.30): for `y₁, y₂ ∈ A₁^j`, `|y₁ A + y₂ A| ≤ F_j |A|`. -/
lemma iter (A A₁ : Finset Rˣ) (K : ℝ) (hK : 0 < K) (c : Rˣ)
    (hadd : (#(toR A + toR A) : ℝ) ≤ K * #A)
    (hgood : ∀ x ∈ A₁, (#A : ℝ) ≤ 2 * K * #(x • A ∩ c • A)) :
    ∀ j, ∀ u ∈ A₁ ^ j, ∀ v ∈ A₁ ^ j, (#(u • toR A + v • toR A) : ℝ) ≤ iterBound K j * #A
  | 0 => by
    intro u hu v hv
    rw [pow_zero, mem_one] at hu hv
    subst hu hv
    simpa [iterBound] using hadd
  | j + 1 => by
    intro u hu v hv
    rw [pow_succ] at hu hv
    obtain ⟨u', hu', x₁, hx₁, rfl⟩ := mem_mul.1 hu
    obtain ⟨v', hv', x₂, hx₂, rfl⟩ := mem_mul.1 hv
    exact step A K (iterBound K j) hK (iterBound_nonneg hK.le j) hadd c x₁ x₂ u' v'
      (hgood x₁ hx₁) (hgood x₂ hx₂) (iter A A₁ K hK c hadd hgood j u' hu' v' hv')

/-- (2.30) for `y₁, y₂ ∈ A₁⁻¹ A₁^k`. -/
lemma iter_div (A A₁ : Finset Rˣ) (K : ℝ) (hK : 0 < K) (c : Rˣ)
    (hadd : (#(toR A + toR A) : ℝ) ≤ K * #A)
    (hgood : ∀ x ∈ A₁, (#A : ℝ) ≤ 2 * K * #(x • A ∩ c • A)) (k : ℕ) :
    ∀ y₁ ∈ A₁ ^ k / A₁, ∀ y₂ ∈ A₁ ^ k / A₁,
      (#(y₁ • toR A + y₂ • toR A) : ℝ) ≤ iterBound K (k + 1) * #A := by
  intro y₁ hy₁ y₂ hy₂
  obtain ⟨w₁, hw₁, a, ha, rfl⟩ := mem_div.1 hy₁
  obtain ⟨w₂, hw₂, b, hb, rfl⟩ := mem_div.1 hy₂
  have e : #((w₁ / a) • toR A + (w₂ / b) • toR A) = #((w₁ * b) • toR A + (w₂ * a) • toR A) := by
    rw [← card_smul_finset (a * b), smul_add, ← mul_smul, ← mul_smul]
    rw [show a * b * (w₁ / a) = w₁ * b by simp [div_eq_mul_inv, mul_comm, mul_left_comm], show a * b * (w₂ / b) = w₂ * a by simp [div_eq_mul_inv, mul_comm, mul_left_comm]]
  rw [e]
  refine iter A A₁ K hK c hadd hgood (k + 1) _ ?_ _ ?_
  · rw [pow_succ]; exact mul_mem_mul hw₁ hb
  · rw [pow_succ]; exact mul_mem_mul hw₂ ha

/-- Bourgain (2005), (2.31)-(2.32): covering `A₁^k` by translates `y A₁`, `y ∈ A₁⁻¹ A₁^k`. -/
lemma cover (A₁ : Finset Rˣ) (k : ℕ) :
    #(toR (A₁ ^ k) + toR (A₁ ^ k)) * (#A₁ * #A₁) ≤
      ∑ y₁ ∈ A₁ ^ k / A₁, ∑ y₂ ∈ A₁ ^ k / A₁, #(y₁ • toR A₁ + y₂ • toR A₁) := by
  set W := A₁ ^ k / A₁
  set X := toR (A₁ ^ k)
  calc #(X + X) * (#A₁ * #A₁) = ∑ _s ∈ X + X, #(A₁ ×ˢ A₁) := by
        rw [sum_const, smul_eq_mul, card_product]
    _ ≤ ∑ s ∈ X + X, #((W ×ˢ W).filter fun y => s ∈ y.1 • toR A₁ + y.2 • toR A₁) := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := mem_add.1 hs
        obtain ⟨w₁, hw₁, rfl⟩ := mem_image.1 hz₁
        obtain ⟨w₂, hw₂, rfl⟩ := mem_image.1 hz₂
        refine card_le_card_of_injOn (fun ab => (w₁ / ab.1, w₂ / ab.2)) ?_ ?_
        · intro ab hab
          rw [coe_product, Set.mem_prod] at hab
          simp only [coe_filter, Set.mem_setOf_eq, mem_product]
          refine ⟨⟨div_mem_div hw₁ hab.1, div_mem_div hw₂ hab.2⟩, ?_⟩
          refine mem_add.2 ⟨(w₁ / ab.1) • (ab.1 : R), ?_, (w₂ / ab.2) • (ab.2 : R), ?_, ?_⟩
          · exact smul_mem_smul_finset (mem_image_of_mem _ hab.1)
          · exact smul_mem_smul_finset (mem_image_of_mem _ hab.2)
          · simp [Units.smul_def, ← Units.val_mul]
        · intro ab _ cd _ h
          simp only [Prod.mk.injEq, div_right_inj] at h
          exact Prod.ext h.1 h.2
    _ = ∑ s ∈ X + X, ∑ y₁ ∈ W, ∑ y₂ ∈ W,
          (if s ∈ y₁ • toR A₁ + y₂ • toR A₁ then 1 else 0) := by
        refine sum_congr rfl fun s _ => ?_
        rw [card_filter, sum_product]
    _ = ∑ y₁ ∈ W, ∑ y₂ ∈ W, ∑ s ∈ X + X,
          (if s ∈ y₁ • toR A₁ + y₂ • toR A₁ then 1 else 0) := by
        rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ y₁ ∈ W, ∑ y₂ ∈ W, #(y₁ • toR A₁ + y₂ • toR A₁) := by
        refine sum_le_sum fun y₁ _ => sum_le_sum fun y₂ _ => ?_
        rw [← card_filter]
        exact card_le_card fun s hs => (mem_filter.1 hs).2

lemma toR_pow (A : Finset Rˣ) (k : ℕ) : toR A ^ k = toR (A ^ k) := by
  exact (image_pow (Units.coeHom R) A k).symm

/-- The constant of the Katz-Tao lemma below. -/
noncomputable def ktBound (K : ℝ) (k : ℕ) : ℝ :=
  (8 * K ^ (2 * k + 5) * iterBound K (k + 1)) ^ (2 * k) * K ^ k * (2 * K)

/-- **Bourgain (2005), Lemma 4** (Lemma 11.2.27 of Chattopadhyay's thesis), with explicit
constants. In a commutative ring, let `A` be a finite set of units with `|A + A| ≤ K |A|` and
`|A · A| ≤ K |A|`. Then for every `k ≥ 1` there is `A₁ ⊆ A` with `|A| ≤ 2K |A₁|` and
`|k A₁^k - k A₁^k| ≤ ktBound K k · |A₁|`. -/
theorem katz_tao (A : Finset Rˣ) (hA : A.Nonempty) (K : ℝ) (hK : 1 ≤ K)
    (hadd : (#(toR A + toR A) : ℝ) ≤ K * #A) (hmul : (#(A * A) : ℝ) ≤ K * #A)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ A₁ ⊆ A, (#A : ℝ) ≤ 2 * K * #A₁ ∧
      (#(k • toR A₁ ^ k - k • toR A₁ ^ k) : ℝ) ≤ ktBound K k * #A₁ := by
  have hK0 : 0 < K := by linarith
  have hApos : (0 : ℝ) < #A := by exact_mod_cast card_pos.2 hA
  -- (2.26)-(2.27): the centre `c` and the set `A₁`
  obtain ⟨c, -, hc⟩ := exists_center A hA
  have hc' : (#A : ℝ) ^ 3 ≤ K * #A * ∑ x ∈ A, (#(x • A ∩ c • A) : ℝ) := by
    have : ((#A ^ 3 : ℕ) : ℝ) ≤ ((#(A * A) * ∑ x ∈ A, #(x • A ∩ c • A) : ℕ) : ℝ) :=
      by exact_mod_cast hc
    push_cast at this
    exact this.trans (mul_le_mul_of_nonneg_right hmul (by positivity))
  set A₁ := A.filter fun x => (#A : ℝ) ≤ 2 * K * #(x • A ∩ c • A)
  have hA₁ : (#A : ℝ) ≤ 2 * K * #A₁ := card_good_ge A c K hK0 hc'
  have hgood : ∀ x ∈ A₁, (#A : ℝ) ≤ 2 * K * #(x • A ∩ c • A) := fun x hx => (mem_filter.1 hx).2
  have hA₁sub : A₁ ⊆ A := filter_subset _ _
  clear_value A₁
  have hA₁pos : (0 : ℝ) < #A₁ := by
    by_contra h; rw [not_lt] at h
    have : (#A₁ : ℝ) = 0 := le_antisymm h (by positivity)
    rw [this] at hA₁; linarith
  have hA₁ne : A₁.Nonempty := card_pos.1 (by exact_mod_cast hA₁pos)
  refine ⟨A₁, hA₁sub, hA₁, ?_⟩
  set F := iterBound K (k + 1)
  have hF : 0 ≤ F := iterBound_nonneg hK0.le _
  set W := A₁ ^ k / A₁
  set X := toR (A₁ ^ k)
  -- size of `W`, by Plünnecke-Ruzsa in the group of units
  have hW : (#W : ℝ) ≤ K ^ (k + 1) * #A := by
    have h1 : #W ≤ #(A ^ k / A ^ 1) := by
      rw [pow_one]; exact card_le_card (div_subset_div (pow_subset_pow_left hA₁sub) hA₁sub)
    have h2 := pluennecke_ruzsa_inequality_pow_div_pow_mul hA A k 1
    have h3 : (#(A ^ k / A ^ 1) : ℝ) ≤ (#(A * A) / #A : ℝ) ^ (k + 1) * #A := by
      have := (NNRat.cast_le (K := ℝ)).2 h2
      push_cast at this; simpa using this
    calc (#W : ℝ) ≤ #(A ^ k / A ^ 1) := by exact_mod_cast h1
      _ ≤ (#(A * A) / #A : ℝ) ^ (k + 1) * #A := h3
      _ ≤ (K * #A / #A) ^ (k + 1) * #A := by gcongr
      _ = K ^ (k + 1) * #A := by field_simp
  -- (2.32): `|X + X| ≤ 4 K^(2k+4) F |A|`
  have hXX : (#(X + X) : ℝ) ≤ 4 * K ^ (2 * k + 4) * F * #A := by
    have h1 := cover A₁ k
    have h2 : ∑ y₁ ∈ W, ∑ y₂ ∈ W, (#(y₁ • toR A₁ + y₂ • toR A₁) : ℝ) ≤
        ∑ _y₁ ∈ W, ∑ _y₂ ∈ W, F * #A := by
      refine sum_le_sum fun y₁ hy₁ => sum_le_sum fun y₂ hy₂ => ?_
      refine le_trans ?_ (iter_div A A₁ K hK0 c hadd hgood k y₁ hy₁ y₂ hy₂)
      have hsub : toR A₁ ⊆ toR A := image_subset_image hA₁sub
      have hc : #(y₁ • toR A₁ + y₂ • toR A₁) ≤ #(y₁ • toR A + y₂ • toR A) :=
        card_le_card (add_subset_add (smul_finset_subset_smul_finset hsub)
          (smul_finset_subset_smul_finset hsub))
      exact Nat.cast_le.mpr hc
    simp only [sum_const, nsmul_eq_mul] at h2
    have h1' : (#(X + X) : ℝ) * (#A₁ * #A₁) ≤ #W * (#W * (F * #A)) := by
      have : ((#(X + X) * (#A₁ * #A₁) : ℕ) : ℝ) ≤
          ((∑ y₁ ∈ W, ∑ y₂ ∈ W, #(y₁ • toR A₁ + y₂ • toR A₁) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; exact this.trans h2
    have hA₁' : (#A : ℝ) / (2 * K) ≤ #A₁ := by rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : (#(X + X) : ℝ) * ((#A / (2 * K)) * (#A / (2 * K))) ≤
        (K ^ (k + 1) * #A) * ((K ^ (k + 1) * #A) * (F * #A)) :=
      calc _ ≤ (#(X + X) : ℝ) * (#A₁ * #A₁) := by gcongr
        _ ≤ _ := h1'
        _ ≤ _ := by gcongr
    have e1 : (#(X + X) : ℝ) * ((#A / (2 * K)) * (#A / (2 * K))) =
        (#(X + X) / (4 * K ^ 2)) * (#A * #A) := by field_simp; ring
    have e2 : (K ^ (k + 1) * #A) * ((K ^ (k + 1) * #A) * (F * #A)) =
        (K ^ (2 * k + 2) * F * #A) * (#A * #A) := by ring
    rw [e1, e2] at h3
    have h4 := le_of_mul_le_mul_right h3 (by positivity)
    rw [div_le_iff₀ (by positivity)] at h4
    calc (#(X + X) : ℝ) ≤ K ^ (2 * k + 2) * F * #A * (4 * K ^ 2) := h4
      _ = 4 * K ^ (2 * k + 4) * F * #A := by ring
  -- `|A₁| ≤ |X| ≤ K^k |A|`
  have hXlow : (#A₁ : ℝ) ≤ #X := by
    obtain ⟨a, ha⟩ := hA₁ne
    have hsub : a ^ (k - 1) • A₁ ⊆ A₁ ^ k := by
      intro z hz
      obtain ⟨b, hb, rfl⟩ := mem_smul_finset.1 hz
      have : A₁ ^ k = A₁ ^ (k - 1) * A₁ := by rw [← pow_succ]; congr 1; omega
      rw [this]; exact mul_mem_mul (pow_mem_pow ha) hb
    rw [card_toR]
    exact_mod_cast (card_smul_finset _ A₁).symm.le.trans (card_le_card hsub)
  have hXup : (#X : ℝ) ≤ K ^ k * #A := by
    rw [card_toR]
    have h2 := pluennecke_ruzsa_inequality_pow_mul hA A k
    have h3 : (#(A ^ k) : ℝ) ≤ (#(A * A) / #A : ℝ) ^ k * #A := by
      have := (NNRat.cast_le (K := ℝ)).2 h2
      push_cast at this; simpa using this
    calc (#(A₁ ^ k) : ℝ) ≤ #(A ^ k) := by exact_mod_cast card_le_card (pow_subset_pow_left hA₁sub)
      _ ≤ (#(A * A) / #A : ℝ) ^ k * #A := h3
      _ ≤ (K * #A / #A) ^ k * #A := by gcongr
      _ = K ^ k * #A := by field_simp
  -- (2.20) from (2.33), by Plünnecke-Ruzsa in the additive group
  have hXne : X.Nonempty := by
    rw [← card_pos]; exact_mod_cast hA₁pos.trans_le hXlow
  have hPR := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hXne X k k
  have hPR' : (#(k • X - k • X) : ℝ) ≤ (#(X + X) / #X : ℝ) ^ (k + k) * #X := by
    have := (NNRat.cast_le (K := ℝ)).2 hPR
    push_cast at this; simpa using this
  rw [toR_pow]
  have hXpos : (0 : ℝ) < #X := hA₁pos.trans_le hXlow
  calc (#(k • X - k • X) : ℝ) ≤ (#(X + X) / #X : ℝ) ^ (k + k) * #X := hPR'
    _ ≤ (4 * K ^ (2 * k + 4) * F * #A / #A₁) ^ (k + k) * (K ^ k * #A) := by
        gcongr
    _ ≤ (4 * K ^ (2 * k + 4) * F * (2 * K * #A₁) / #A₁) ^ (k + k) * (K ^ k * (2 * K * #A₁)) := by
        gcongr
    _ = ktBound K k * #A₁ := by
        unfold ktBound
        rw [show 4 * K ^ (2 * k + 4) * F * (2 * K * #A₁) / #A₁ = 8 * K ^ (2 * k + 5) * F by
          field_simp; ring, show k + k = 2 * k by ring]
        ring

end Ring

end SumProduct4
