/-
# Mixing in quasirandom groups (App. C.3, Proposition C.13)

The paper states quasirandomness through `D_H`, the least dimension of a nontrivial irreducible
complex representation. Its proof of mixing uses only the representations that occur inside the
functions on `H` of mean zero, with right translation. `IsQuasirandom H D` is that property,
for real-valued functions: every nonzero right-invariant space of mean-zero functions has
dimension at least `D`.
-/
import Mathlib

open Finset

namespace Cnmc

namespace Explicit

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H]

/-- Every nonzero space of functions `H → ℝ` of mean zero that is invariant under right
translations has dimension at least `D`. -/
def IsQuasirandom (H : Type*) [Group H] [Fintype H] (D : ℕ) : Prop :=
  ∀ W : Submodule ℝ (H → ℝ), (∀ g : H, ∀ φ ∈ W, (fun x => φ (x * g)) ∈ W) →
    (∀ φ ∈ W, ∑ x, φ x = 0) → W ≠ ⊥ → D ≤ Module.finrank ℝ W

section Operator

variable (K : H → ℝ)

/-- Left convolution `φ ↦ (x ↦ Σ_y K(x y⁻¹) φ(y))`. -/
noncomputable def convOp : EuclideanSpace ℝ H →ₗ[ℝ] EuclideanSpace ℝ H :=
  Matrix.toEuclideanLin (Matrix.of fun x y => K (x * y⁻¹))

lemma convOp_apply (φ : EuclideanSpace ℝ H) (x : H) :
    convOp K φ x = ∑ y, K (x * y⁻¹) * φ y := by
  simp [convOp, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Right translation. -/
noncomputable def rtr (g : H) (φ : EuclideanSpace ℝ H) : EuclideanSpace ℝ H :=
  WithLp.toLp 2 (fun x => φ (x * g))

@[simp] lemma rtr_apply (g : H) (φ : EuclideanSpace ℝ H) (x : H) : rtr g φ x = φ (x * g) := rfl

lemma convOp_rtr (g : H) (φ : EuclideanSpace ℝ H) : convOp K (rtr g φ) = rtr g (convOp K φ) := by
  ext x
  rw [rtr_apply, convOp_apply, convOp_apply]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun y => by simp [mul_assoc])

lemma inner_rtr (g : H) (φ χ : EuclideanSpace ℝ H) :
    inner ℝ (rtr g φ) χ = inner ℝ φ (rtr g⁻¹ χ) := by
  simp only [PiLp.inner_apply, rtr_apply]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun y => by simp [mul_assoc])

/-- The operator bound behind Proposition C.13. -/
theorem convOp_bound {D : ℕ} (hD : 0 < D) (hq : IsQuasirandom H D) (hK : ∑ x, K x = 0)
    (φ : EuclideanSpace ℝ H) :
    ‖convOp K φ‖ ^ 2 ≤ (Fintype.card H * ∑ x, K x ^ 2) / D * ‖φ‖ ^ 2 := by
  set T := convOp K with hT
  set S := T.adjoint ∘ₗ T with hSdef
  have hSinner : ∀ a b, inner ℝ a (S b) = inner ℝ (T a) (T b) := by
    intro a b; simp [S, LinearMap.adjoint_inner_right]
  have hS : S.IsSymmetric := by
    intro a b
    rw [hSinner, real_inner_comm, hSinner, real_inner_comm]
  set C : ℝ := (Fintype.card H * ∑ x, K x ^ 2) / D
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hC : 0 ≤ C := by positivity
  -- every eigenvalue of `S` is at most `C`
  have heig : ∀ (l : ℝ) (v : EuclideanSpace ℝ H), v ≠ 0 → S v = l • v → l ≤ C := by
    intro l v hv hSv
    by_contra hlt
    push Not at hlt
    have hl : 0 < l := hC.trans_lt hlt
    set W := Module.End.eigenspace S l
    have hvW : v ∈ W := Module.End.mem_eigenspace_iff.2 hSv
    -- invariance
    have hinv : ∀ g, ∀ w ∈ W, rtr g w ∈ W := by
      intro g w hw
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      refine ext_inner_left ℝ fun a => ?_
      rw [hSinner, hT, convOp_rtr, real_inner_comm, inner_rtr, ← convOp_rtr, ← hT,
        real_inner_comm, ← hSinner, hw, inner_smul_right, inner_smul_right, real_inner_comm,
        ← inv_inv g, ← inner_rtr, real_inner_comm, inv_inv]
    -- mean zero
    have hmean : ∀ w ∈ W, ∑ x, w x = 0 := by
      intro w hw
      rw [Module.End.mem_eigenspace_iff] at hw
      set o : EuclideanSpace ℝ H := WithLp.toLp 2 (fun _ => 1)
      have hTo : T o = 0 := by
        ext x
        rw [hT, convOp_apply]
        simp only [o, mul_one, PiLp.zero_apply]
        rw [← hK]
        exact Fintype.sum_equiv ((Equiv.inv H).trans (Equiv.mulLeft x)) _ _ (fun y => rfl)
      have h1 : inner ℝ o (S w) = 0 := by rw [hSinner, hTo, inner_zero_left]
      rw [hw, inner_smul_right] at h1
      have h2 : inner ℝ o w = ∑ x, w x := by simp [PiLp.inner_apply, o]
      rw [h2] at h1
      exact (mul_eq_zero.1 h1).resolve_left hl.ne'
    -- dimension
    have hdim : D ≤ Module.finrank ℝ W := by
      set e := (WithLp.linearEquiv 2 ℝ (H → ℝ))
      have := hq (W.map e.toLinearMap) ?_ ?_ ?_
      · rwa [LinearEquiv.finrank_map_eq e W] at this
      · rintro g _ ⟨w, hw, rfl⟩
        exact ⟨rtr g w, hinv g w hw, rfl⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact hmean w hw
      · intro h
        rw [Submodule.map_eq_bot_iff] at h
        rw [h] at hvW
        exact hv (by simpa using hvW)
    -- Bessel
    set b := stdOrthonormalBasis ℝ W
    have hon : Orthonormal ℝ (fun i => (b i : EuclideanSpace ℝ H)) :=
      b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
    have hTb : ∀ i, ‖T (b i : EuclideanSpace ℝ H)‖ ^ 2 = l := by
      intro i
      have hb := (Module.End.mem_eigenspace_iff.1 (b i).2)
      rw [← real_inner_self_eq_norm_sq, ← hSinner, hb, inner_smul_right,
        real_inner_self_eq_norm_sq, hon.1 i]
      ring
    have hrow : ∑ i, ‖T (b i : EuclideanSpace ℝ H)‖ ^ 2 ≤ Fintype.card H * ∑ x, K x ^ 2 := by
      have e1 : ∀ i, ‖T (b i : EuclideanSpace ℝ H)‖ ^ 2 =
          ∑ x, ‖inner ℝ (b i : EuclideanSpace ℝ H)
            (WithLp.toLp 2 (fun y => K (x * y⁻¹)) : EuclideanSpace ℝ H)‖ ^ 2 := by
        intro i
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hT, convOp_apply]
        simp [PiLp.inner_apply]
      rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_comm]
      have e2 : ∀ x : H, ∑ i, ‖inner ℝ (b i : EuclideanSpace ℝ H)
            (WithLp.toLp 2 (fun y => K (x * y⁻¹)) : EuclideanSpace ℝ H)‖ ^ 2 ≤ ∑ y, K y ^ 2 := by
        intro x
        refine (hon.sum_inner_products_le _).trans_eq ?_
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        exact Fintype.sum_equiv ((Equiv.inv H).trans (Equiv.mulLeft x)) _ _ (fun y => rfl)
      refine (Finset.sum_le_sum fun x _ => e2 x).trans_eq ?_
      simp
    simp only [hTb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrow
    have : (D : ℝ) * l ≤ Fintype.card H * ∑ x, K x ^ 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hdim) hl.le).trans hrow
    have : l ≤ C := by rw [le_div_iff₀ hDr]; linarith
    linarith
  -- diagonalise
  set n := Module.finrank ℝ (EuclideanSpace ℝ H)
  have hn : Module.finrank ℝ (EuclideanSpace ℝ H) = n := rfl
  set b := hS.eigenvectorBasis hn
  have hSb : ∀ i, S (b i) = hS.eigenvalues hn i • b i := fun i => by
    exact hS.apply_eigenvectorBasis hn i
  have hle : ∀ i, hS.eigenvalues hn i ≤ C := fun i => heig _ (b i)
    (b.orthonormal.ne_zero i) (hSb i)
  have h1 : ‖T φ‖ ^ 2 = ∑ i, hS.eigenvalues hn i * (inner ℝ (b i) φ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hSinner, ← b.sum_inner_mul_inner φ (S φ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hS, hSb, inner_smul_left, real_inner_comm φ (b i)]
    simp; ring
  have h2 : ‖φ‖ ^ 2 = ∑ i, (inner ℝ (b i) φ) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right φ]; simp
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)

end Operator

/-- Proposition C.13 (mixing). -/
theorem mixing {D : ℕ} (hD : 0 < D) (hq : IsQuasirandom H D) (A B C : Finset H) :
    |(((A ×ˢ B).filter (fun z => z.1 * z.2 ∈ C)).card : ℝ) -
        A.card * B.card * C.card / Fintype.card H| ≤
      √(A.card * B.card * C.card * Fintype.card H / D) := by
  have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  set K : H → ℝ := fun x => (if x ∈ A then 1 else 0) - A.card / Fintype.card H
  have hK : ∑ x, K x = 0 := by
    simp only [K, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp; ring
  have hK2 : ∑ x, K x ^ 2 ≤ A.card := by
    have : ∀ x, K x ^ 2 = (if x ∈ A then 1 else 0) * (1 - 2 * (A.card / Fintype.card H : ℝ)) +
        (A.card / Fintype.card H : ℝ) ^ 2 := by
      intro x; simp only [K]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have : (A.card * 1 * (1 - 2 * (A.card / Fintype.card H : ℝ)) +
      Fintype.card H * (A.card / Fintype.card H : ℝ) ^ 2) =
        A.card - (A.card : ℝ) ^ 2 / Fintype.card H := by field_simp; ring
    rw [this]
    have : 0 ≤ (A.card : ℝ) ^ 2 / Fintype.card H := by positivity
    linarith
  set β : EuclideanSpace ℝ H := WithLp.toLp 2 (fun x => if x ∈ B then 1 else 0)
  set c : EuclideanSpace ℝ H := WithLp.toLp 2 (fun x => if x ∈ C then 1 else 0)
  have hβ : ‖β‖ ^ 2 = B.card := by
    rw [EuclideanSpace.norm_sq_eq]; simp [β, apply_ite]
  have hc : ‖c‖ ^ 2 = C.card := by
    rw [EuclideanSpace.norm_sq_eq]; simp [c, apply_ite]
  have hinner : inner ℝ c (convOp K β) =
      (((A ×ˢ B).filter (fun z => z.1 * z.2 ∈ C)).card : ℝ) -
        A.card * B.card * C.card / Fintype.card H := by
    have e1 : inner ℝ c (convOp K β) = ∑ x ∈ C, ∑ y ∈ B, K (x * y⁻¹) := by
      simp only [PiLp.inner_apply, convOp_apply, c, β]
      simp [Finset.sum_ite_mem]
    rw [e1]
    simp only [K, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    · rw [← Finset.sum_product' (f := fun x y => if x * y⁻¹ ∈ A then (1 : ℝ) else 0),
        Finset.sum_boole]
      congr 1
      refine Finset.card_bij' (fun z _ => (z.1 * z.2⁻¹, z.2)) (fun z _ => (z.1 * z.2, z.2))
        ?_ ?_ ?_ ?_ <;> simp +contextual
    · ring
  rw [← hinner]
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  apply Real.abs_le_sqrt
  calc (inner ℝ c (convOp K β)) ^ 2 ≤ (‖c‖ * ‖convOp K β‖) ^ 2 := by
        rw [sq_le_sq]
        exact (abs_real_inner_le_norm _ _).trans (le_abs_self _)
    _ = C.card * ‖convOp K β‖ ^ 2 := by rw [mul_pow, hc]
    _ ≤ C.card * ((Fintype.card H * ∑ x, K x ^ 2) / D * ‖β‖ ^ 2) := by
        gcongr; exact convOp_bound K hD hq hK β
    _ ≤ C.card * ((Fintype.card H * A.card) / D * B.card) := by rw [hβ]; gcongr
    _ = _ := by ring

end Explicit

end Cnmc
