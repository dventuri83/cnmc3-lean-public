/-
# Approximate groups, and the cited non-commutative Balog–Szemerédi–Gowers theorem
(App. A.3, App. C.5: (T1) and Lemma C.20)
-/
import Mathlib

open Finset
open scoped Pointwise Combinatorics.Additive

namespace Cnmc

namespace Explicit

/-- `λ`-approximate group [Tao08, Def. 3.8]: finite, nonempty, symmetric, and there is a
symmetric `X ⊆ H·H` with `|X| ≤ λ` and `H·H ⊆ X·H`. -/
structure IsApproxGroup {G : Type*} [Group G] [DecidableEq G] (lam : ℝ) (H : Finset G) :
    Prop where
  nonempty : H.Nonempty
  symm : H⁻¹ = H
  cover : ∃ X : Finset G, X⁻¹ = X ∧ X ⊆ H * H ∧ (X.card : ℝ) ≤ lam ∧ H * H ⊆ X * H

/-- The cited result (T1) = [Tao08, Thm. 5.4, (i)⇒(iv)], with constant `C₁`. It enters
Theorem 4.3 as an explicit hypothesis. `Eₘ[A, B]` is Mathlib's multiplicative energy
`#{(a, a', b, b') : a b = a' b'}`. -/
def TaoBSG.{u} (C₁ : ℝ) : Prop :=
  ∀ (G : Type u) [Group G] [DecidableEq G] (lam : ℝ), 1 ≤ lam →
    ∀ A B : Finset G, A.Nonempty → B.Nonempty →
      (A.card : ℝ) ^ (3 / 2 : ℝ) * (B.card : ℝ) ^ (3 / 2 : ℝ) / lam ≤ (Eₘ[A, B] : ℝ) →
      ∃ H : Finset G, IsApproxGroup (C₁ * lam ^ C₁) H ∧
        (H.card : ℝ) ≤ C₁ * lam ^ C₁ * (A.card : ℝ) ^ (1 / 2 : ℝ) * (B.card : ℝ) ^ (1 / 2 : ℝ) ∧
        ∃ x y : G, (A.card : ℝ) / (C₁ * lam ^ C₁) ≤ ((A ∩ ({x} * H)).card : ℝ) ∧
          (B.card : ℝ) / (C₁ * lam ^ C₁) ≤ ((B ∩ (H * {y})).card : ℝ)

namespace IsApproxGroup

section
variable {G : Type*} [Group G] [DecidableEq G] {lam : ℝ} {H : Finset G}

lemma inv_mem (h : IsApproxGroup lam H) {a : G} (ha : a ∈ H) : a⁻¹ ∈ H := by
  rw [← h.symm]; exact Finset.inv_mem_inv ha

lemma one_mem_sq (h : IsApproxGroup lam H) : (1 : G) ∈ H ^ 2 := by
  obtain ⟨a, ha⟩ := h.nonempty
  rw [sq]
  exact Finset.mem_mul.2 ⟨a, ha, a⁻¹, h.inv_mem ha, mul_inv_cancel a⟩

/-- `|H^{j+1}| ≤ λ^j |H|`. -/
lemma card_pow (h : IsApproxGroup lam H) (j : ℕ) :
    ((H ^ (j + 1)).card : ℝ) ≤ lam ^ j * H.card := by
  obtain ⟨X, -, -, hX, hcov⟩ := h.cover
  have hsub : H ^ (j + 1) ⊆ X ^ j * H := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc H ^ (j + 1 + 1) = H ^ (j + 1) * H := pow_succ _ _
        _ ⊆ X ^ j * H * H := Finset.mul_subset_mul_right ih
        _ = X ^ j * (H * H) := mul_assoc _ _ _
        _ ⊆ X ^ j * (X * H) := Finset.mul_subset_mul_left hcov
        _ = X ^ (j + 1) * H := by rw [pow_succ, mul_assoc]
  have h1 : (H ^ (j + 1)).card ≤ X.card ^ j * H.card :=
    (Finset.card_le_card hsub).trans (Finset.card_mul_le.trans
      (Nat.mul_le_mul_right _ Finset.card_pow_le))
  calc ((H ^ (j + 1)).card : ℝ) ≤ (X.card : ℝ) ^ j * H.card := by exact_mod_cast h1
    _ ≤ lam ^ j * H.card := by gcongr

end

section Kernel

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {lam : ℝ} {H : Finset (G × G)}

/-- `𝒟_j = π₁(H^j ∩ (G × {1}))`. -/
def ker (H : Finset (G × G)) (j : ℕ) : Finset G := univ.filter (fun a => (a, (1 : G)) ∈ H ^ j)

lemma mem_ker {j : ℕ} {a : G} : a ∈ ker H j ↔ (a, (1 : G)) ∈ H ^ j := by simp [ker]

/-- Lemma C.20(a). -/
lemma ker_mul {i j : ℕ} {a b : G} (ha : a ∈ ker H i) (hb : b ∈ ker H j) :
    a * b ∈ ker H (i + j) := by
  rw [mem_ker] at *
  rw [pow_add]
  exact Finset.mem_mul.2 ⟨_, ha, _, hb, by simp⟩

/-- Lemma C.20(b), multiplied out: `|𝒟_j|·|π₂(H)| ≤ λ^j |H|`. -/
lemma ker_card (h : IsApproxGroup lam H) (j : ℕ) :
    ((ker H j).card : ℝ) * (H.image Prod.snd).card ≤ lam ^ j * H.card := by
  refine le_trans ?_ (h.card_pow j)
  rw [← Nat.cast_mul, ← Finset.card_product]
  norm_cast
  have hch : ∀ w ∈ H.image Prod.snd, ∃ a : G, (a, w) ∈ H := by
    intro w hw
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨a, hab⟩
  choose! c hc using hch
  refine Finset.card_le_card_of_injOn (fun z => (z.1, (1 : G)) * (c z.2, z.2)) ?_ ?_
  · rintro ⟨d, w⟩ hz
    obtain ⟨hd, hw⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hz)
    rw [Finset.mem_coe, pow_succ]
    exact Finset.mem_mul.2 ⟨_, mem_ker.1 hd, _, hc w hw, rfl⟩
  · rintro ⟨d, w⟩ _ ⟨d', w'⟩ _ heq
    simp only [Prod.mk_mul_mk, one_mul, Prod.mk.injEq] at heq
    obtain ⟨h1, rfl⟩ := heq
    simpa using h1

/-- Lemma C.20(c). -/
lemma ker_conj (h : IsApproxGroup lam H) {j : ℕ} {k a : G} (hk : k ∈ H.image Prod.fst)
    (ha : a ∈ ker H j) : k * a * k⁻¹ ∈ ker H (j + 2) := by
  obtain ⟨⟨k, l⟩, hkl, rfl⟩ := Finset.mem_image.1 hk
  rw [mem_ker] at *
  have e : j + 2 = 1 + j + 1 := by ring
  rw [e, pow_succ, pow_add, pow_one]
  exact Finset.mem_mul.2 ⟨_, Finset.mem_mul.2 ⟨_, hkl, _, ha, rfl⟩, _, h.inv_mem hkl, by simp⟩

end Kernel

end IsApproxGroup

end Explicit

end Cnmc
