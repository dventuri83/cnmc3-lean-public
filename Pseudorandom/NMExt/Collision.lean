/-
Part of the proof of (L1): Lemma 11.2.15 of Chattopadhyay's thesis (2016), in the form of a
collision bound for the good part of `A₁ ⊙ A₂ + A₃`.
-/
import Mathlib
import Pseudorandom.NMExt.Friendly

open Finset
open scoped Pointwise Combinatorics.Additive

namespace NMExt

open SumProduct4

/-- The indicator of a proposition, as a real number. -/
noncomputable def ind (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

lemma ind_nonneg (P : Prop) [Decidable P] : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (P : Prop) [Decidable P] : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num

section Energy
variable {G : Type*} [DecidableEq G] [Fintype G]

/-- The additive energy as a sum of squares of representation numbers. -/
lemma addEnergy_eq_sum_ind [AddGroup G] (X Y : Finset G) :
    (E[X, Y] : ℝ) = ∑ z, (∑ x ∈ X, ∑ y ∈ Y, ind (x + y = z)) ^ 2 := by
  rw [addEnergy_eq_sum_sq]; push_cast
  refine sum_congr rfl fun z _ => ?_
  rw [card_filter, sum_product]; push_cast; rfl

/-- The multiplicative energy as a sum of squares of representation numbers. -/
lemma mulEnergy_eq_sum_ind [Group G] (X Y : Finset G) :
    (Eₘ[X, Y] : ℝ) = ∑ z, (∑ x ∈ X, ∑ y ∈ Y, ind (x * y = z)) ^ 2 := by
  rw [mulEnergy_eq_sum_sq]; push_cast
  refine sum_congr rfl fun z _ => ?_
  rw [card_filter, sum_product]; push_cast; rfl

end Energy

variable {p : ℕ} [Fact p.Prime]

/-- The representation numbers of `X · u + Y`, for a unit `u`, have the energy of `X + u⁻¹ Y`. -/
lemma sum_sq_rep_mul_add (X Y : Finset (R4 p)) (u : (R4 p)ˣ) :
    ∑ z, (∑ x ∈ X, ∑ y ∈ Y, ind (x * u + y = z)) ^ 2 = (E[X, u⁻¹ • Y] : ℝ) := by
  rw [addEnergy_eq_sum_ind]
  -- reindex `z = u w`
  rw [← Equiv.sum_comp (Units.mulLeft u)]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [show u⁻¹ • Y = Y.image (fun y => u⁻¹ • y) from rfl,
    sum_image fun y _ y' _ h => MulAction.injective (u⁻¹) h]
  refine sum_congr rfl fun y _ => ?_
  unfold ind
  congr 1
  apply propext
  simp only [Units.mulLeft_apply, Units.smul_def, smul_eq_mul]
  have hinv : (↑u⁻¹ : R4 p) * u = 1 := Units.inv_mul u
  have hinv' : (u : R4 p) * ↑u⁻¹ = 1 := Units.mul_inv u
  constructor
  · intro h
    calc x + ↑u⁻¹ * y = ↑u⁻¹ * (x * u + y) := by
          rw [mul_add, mul_comm x, ← mul_assoc, hinv, one_mul]
      _ = ↑u⁻¹ * (u * w) := by rw [h]
      _ = w := by rw [← mul_assoc, hinv, one_mul]
  · intro h
    rw [← h]
    calc x * u + y = u * x + u * (↑u⁻¹ * y) := by rw [← mul_assoc, hinv', one_mul, mul_comm]
      _ = u * (x + ↑u⁻¹ * y) := by ring

/-- The representation numbers of `X Y + a` (products of units, translated) have the
multiplicative energy of `X, Y`. -/
lemma sum_sq_rep_mul_translate (X Y : Finset (R4 p)ˣ) (a : R4 p) :
    ∑ z, (∑ x ∈ X, ∑ y ∈ Y, ind (((x * y : (R4 p)ˣ) : R4 p) + a = z)) ^ 2 = (Eₘ[X, Y] : ℝ) := by
  rw [mulEnergy_eq_sum_ind]
  -- shift by `a`
  rw [← Equiv.sum_comp (Equiv.addRight a)]
  simp only [Equiv.coe_addRight, add_left_inj]
  -- only units contribute
  set K : R4 p → ℝ := fun z => (∑ x ∈ X, ∑ y ∈ Y, ind (((x * y : (R4 p)ˣ) : R4 p) = z)) ^ 2
  change ∑ z, K z = _
  rw [← sum_subset (subset_univ (univ.map ⟨((↑) : (R4 p)ˣ → R4 p), Units.val_injective⟩))
    fun z _ hz => ?_, sum_map]
  · refine sum_congr rfl fun w _ => ?_
    simp only [K, Function.Embedding.coeFn_mk]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold ind; congr 1; exact propext Units.val_inj
  · have : ∀ x ∈ X, ∀ y ∈ Y, ind (((x * y : (R4 p)ˣ) : R4 p) = z) = 0 := fun x _ y _ => by
      unfold ind; rw [if_neg]; rintro rfl; exact hz (mem_map.2 ⟨x * y, mem_univ _, rfl⟩)
    simp only [K]
    rw [sum_eq_zero fun x hx => sum_eq_zero fun y hy => this x hx y hy]
    norm_num

/-- **Lemma 11.2.15**, the good part: if `Ap` is plus-friendly and `At` times-friendly (disjoint),
`A₂` a set of units and `A₃` a set, both of size between `p^2 / l` and `p^2`, then the
representation numbers of `a₁ a₂ + a₃` with `a₁ ∈ Ap ∪ At` satisfy
`∑_z r(z)^2 · p^2 l^12 ≤ ((|Ap| + |At|) |A₂| |A₃|)^2`. -/
theorem collision_good (l : ℝ) (hl : 1 ≤ l) (Ap At A₂ : Finset (R4 p)ˣ) (A₃ : Finset (R4 p))
    (hdis : Disjoint Ap At) (hPF : PF l (toR Ap)) (hTF : TF l At)
    (hA₂ : P2 p / l ≤ #A₂) (hA₂le : (#A₂ : ℝ) ≤ P2 p) (hA₃ : P2 p / l ≤ #A₃)
    (hA₃le : (#A₃ : ℝ) ≤ P2 p) :
    (∑ z, (∑ a₁ ∈ toR Ap ∪ toR At, ∑ a₂ ∈ A₂, ∑ a₃ ∈ A₃, ind (a₁ * a₂ + a₃ = z)) ^ 2) *
      (P2 p * l ^ 12) ≤ (((#Ap : ℝ) + #At) * #A₂ * #A₃) ^ 2 := by
  have hQ : 0 < P2 p * l ^ 12 := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  set q := Real.sqrt (P2 p * l ^ 12)
  have hq : 0 < q := Real.sqrt_pos.2 hQ
  have hq2 : q ^ 2 = P2 p * l ^ 12 := Real.sq_sqrt hQ.le
  -- split the representation numbers
  have hsplit : ∀ z, (∑ a₁ ∈ toR Ap ∪ toR At, ∑ a₂ ∈ A₂, ∑ a₃ ∈ A₃, ind (a₁ * a₂ + a₃ = z)) =
      (∑ a₂ ∈ A₂, ∑ a₁ ∈ toR Ap, ∑ a₃ ∈ A₃, ind (a₁ * a₂ + a₃ = z)) +
        ∑ a₃ ∈ A₃, ∑ a₁ ∈ At, ∑ a₂ ∈ A₂, ind (((a₁ * a₂ : (R4 p)ˣ) : R4 p) + a₃ = z) := by
    intro z
    rw [sum_union (disjoint_toR hdis)]
    congr 1
    · exact sum_comm
    · rw [sum_image fun x _ y _ h => Units.val_injective h]
      rw [show (∑ a₁ ∈ At, ∑ a₂ ∈ A₂, ∑ a₃ ∈ A₃, ind ((a₁ : R4 p) * a₂ + a₃ = z)) =
          ∑ a₁ ∈ At, ∑ a₃ ∈ A₃, ∑ a₂ ∈ A₂, ind ((a₁ : R4 p) * a₂ + a₃ = z) from
            sum_congr rfl fun _ _ => sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun a₃ _ => sum_congr rfl fun a₁ _ => sum_congr rfl fun a₂ _ => ?_
      rw [Units.val_mul]
  simp_rw [hsplit]
  have h1 : ∑ z, (∑ a₂ ∈ A₂, ∑ a₁ ∈ toR Ap, ∑ a₃ ∈ A₃, ind (a₁ * a₂ + a₃ = z)) ^ 2 ≤
      (∑ _a₂ ∈ A₂, (#Ap : ℝ) * #A₃ / q) ^ 2 := by
    refine sum_sq_sum_le univ A₂ (fun a₂ z => ∑ a₁ ∈ toR Ap, ∑ a₃ ∈ A₃, ind (a₁ * a₂ + a₃ = z)) _
      (fun _ _ => by positivity) fun a₂ _ => ?_
    rw [sum_sq_rep_mul_add, div_pow, hq2, le_div_iff₀ hQ]
    have := hPF (a₂⁻¹ • A₃) (by rwa [card_smul_finset]) (by rwa [card_smul_finset])
    rw [card_smul_finset, card_toR] at this
    rw [mul_pow]; exact this
  have h2 : ∑ z, (∑ a₃ ∈ A₃, ∑ a₁ ∈ At, ∑ a₂ ∈ A₂,
      ind (((a₁ * a₂ : (R4 p)ˣ) : R4 p) + a₃ = z)) ^ 2 ≤ (∑ _a₃ ∈ A₃, (#At : ℝ) * #A₂ / q) ^ 2 := by
    refine sum_sq_sum_le univ A₃ (fun a₃ z => ∑ a₁ ∈ At, ∑ a₂ ∈ A₂,
      ind (((a₁ * a₂ : (R4 p)ˣ) : R4 p) + a₃ = z)) _ (fun _ _ => by positivity) fun a₃ _ => ?_
    rw [sum_sq_rep_mul_translate, div_pow, hq2, le_div_iff₀ hQ, mul_pow]
    exact hTF A₂ hA₂ hA₂le
  have := sum_sq_add_le univ _ _ (by positivity) (by positivity) h1 h2
  simp only [sum_const, nsmul_eq_mul] at this
  have e : ((#A₂ : ℝ) * (#Ap * #A₃ / q) + #A₃ * (#At * #A₂ / q)) ^ 2 =
      (((#Ap : ℝ) + #At) * #A₂ * #A₃) ^ 2 / q ^ 2 := by
    field_simp
  rw [e, hq2, le_div_iff₀ hQ] at this
  exact this

end NMExt
