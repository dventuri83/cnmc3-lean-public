/-
# Tao's theorem (T1), proved (App. A.3 and C.5; [Tao08, Thm. 5.4, (i)⇒(iv)])

The proof is that of [Tao08]: the Balog–Szemerédi–Gowers step (`BSG.bsg`), the symmetric set `S` of
[Tao08, Proposition 4.5], and the covering lemma. The triangle inequality, the covering lemma and the
bound on the powers of sets of small tripling are in Mathlib.
-/
import CnmcLean.Explicit.ApproxGroup
import CnmcLean.Explicit.BSG

open Finset
open scoped Pointwise Combinatorics.Additive

namespace Cnmc

namespace Explicit

namespace BSG

variable {G : Type*} [Group G] [DecidableEq G]

/-- [Tao08, Proposition 4.5] for `n = 3`: a set of small doubling `|A·A⁻¹| ≤ K|A|` has a large
symmetric set `S` with `|A·S³·A⁻¹| ≤ 8K⁷|A|`. -/
lemma exists_symmetric {A : Finset G} {K : ℝ} (hA : A.Nonempty) (hK : 0 < K)
    (h : ((A * A⁻¹).card : ℝ) ≤ K * A.card) :
    ∃ S : Finset G, 1 ∈ S ∧ S⁻¹ = S ∧ (A.card : ℝ) ≤ 2 * K * S.card ∧
      ((A * S ^ 3 * A⁻¹).card : ℝ) ≤ 8 * K ^ 7 * A.card := by
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hAA : (0 : ℝ) < (A * A⁻¹).card := by exact_mod_cast (hA.mul hA.inv).card_pos
  have hK1 : 1 ≤ K := by
    have : (A.card : ℝ) ≤ (A * A⁻¹).card := by
      exact_mod_cast Finset.card_le_card_mul_right hA.inv
    by_contra hlt
    nlinarith [not_le.1 hlt]
  -- `m x = |A ∩ A x|`, written as the number of `u ∈ A` with `u x ∈ A`
  set m : G → ℕ := fun x => (A.filter fun u => u * x ∈ A).card with hm
  have hmle : ∀ x, (m x : ℝ) ≤ A.card := fun x => by exact_mod_cast Finset.card_filter_le _ _
  have hminv : ∀ x, m x⁻¹ = m x := by
    intro x
    refine Finset.card_bij' (fun u _ => u * x⁻¹) (fun u _ => u * x) ?_ ?_ ?_ ?_ <;>
      simp +contextual [Finset.mem_filter]
  set S := (A⁻¹ * A).filter fun x => (A.card : ℝ) / (2 * K) < m x with hS
  have hmem : ∀ x, x ∈ S ↔ (A.card : ℝ) / (2 * K) < m x := by
    intro x
    rw [hS, Finset.mem_filter, and_iff_right_iff_imp]
    intro hx
    have : 0 < m x := by
      have : (0 : ℝ) < m x := lt_of_le_of_lt (by positivity) hx
      exact_mod_cast this
    obtain ⟨u, hu⟩ := Finset.card_pos.1 this
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_mul.2 ⟨u⁻¹, Finset.inv_mem_inv h1, u * x, h2, by group⟩
  have hrep : ∀ x, ((A⁻¹ ×ˢ A).filter fun z => z.1 * z.2 = x).card = m x := by
    intro x
    refine Finset.card_bij' (fun z _ => z.1⁻¹) (fun u _ => (u⁻¹, u * x)) ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ hz
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
      obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
      refine Finset.mem_filter.2 ⟨Finset.mem_inv'.1 h3, ?_⟩
      simp only at h2 h4 ⊢
      rw [← h2]; simpa using h4
    · intro u hu
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.inv_mem_inv h1, h2⟩, by simp⟩
    · rintro ⟨p, q⟩ hz
      have h2 := (Finset.mem_filter.1 hz).2
      simp only at h2 ⊢
      rw [← h2]; simp
    · intro u _; simp
  have hsum1 : ∑ x ∈ A⁻¹ * A, (m x : ℝ) = (A.card : ℝ) ^ 2 := by
    have : (A⁻¹ ×ˢ A).card = ∑ x ∈ A⁻¹ * A, m x := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun z : G × G => z.1 * z.2) (t := A⁻¹ * A)
        fun z hz => Finset.mul_mem_mul (Finset.mem_product.1 hz).1 (Finset.mem_product.1 hz).2]
      exact Finset.sum_congr rfl fun x _ => hrep x
    rw [Finset.card_product, Finset.card_inv] at this
    rw [← Nat.cast_sum, ← this]; push_cast; ring
  -- the energies of `(A⁻¹, A)` and `(A, A⁻¹)` are equal
  have henergy : Eₘ[A, A⁻¹] = Eₘ[A⁻¹, A] := by
    rw [mulEnergy_eq_card_filter, mulEnergy, eq_comm]
    refine Finset.card_bij' (fun z _ => ((z.1.2⁻¹, z.1.1), (z.2.2, z.2.1⁻¹)))
      (fun z _ => ((z.1.2, z.1.1⁻¹), (z.2.2⁻¹, z.2.1))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨p, q⟩, u, v⟩ hz
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inv'] at hz ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hz
      refine ⟨⟨⟨h2, h1⟩, h4, by simpa using h3⟩, ?_⟩
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h5]; group
    · rintro ⟨⟨p, q⟩, u, v⟩ hz
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inv'] at hz ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hz
      refine ⟨⟨⟨h2, by simpa using h1⟩, h4, h3⟩, ?_⟩
      have : q = p⁻¹ * (u * v) := by rw [← h5]; group
      rw [this]; group
    · rintro ⟨⟨p, q⟩, u, v⟩ _; simp
    · rintro ⟨⟨p, q⟩, u, v⟩ _; simp
  have hsum2 : (A.card : ℝ) ^ 3 / K ≤ ∑ x ∈ A⁻¹ * A, (m x : ℝ) ^ 2 := by
    have h1 := le_card_mul_mul_mulEnergy A A⁻¹
    rw [Finset.card_inv, henergy, mulEnergy_eq_sum_sq'] at h1
    simp_rw [hrep] at h1
    have h2 : (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 ≤
        (A * A⁻¹).card * ∑ x ∈ A⁻¹ * A, (m x : ℝ) ^ 2 := by exact_mod_cast h1
    have h0 : 0 ≤ ∑ x ∈ A⁻¹ * A, (m x : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : (A.card : ℝ) * A.card ^ 3 ≤ A.card * (K * ∑ x ∈ A⁻¹ * A, (m x : ℝ) ^ 2) := by
      calc (A.card : ℝ) * A.card ^ 3 = (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 := by ring
        _ ≤ _ := h2
        _ ≤ (K * A.card) * ∑ x ∈ A⁻¹ * A, (m x : ℝ) ^ 2 := by gcongr
        _ = _ := by ring
    rw [div_le_iff₀ hK, mul_comm]
    exact le_of_mul_le_mul_left h3 ha
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [hmem]
    have : m 1 = A.card := by simp [hm]
    rw [this, div_lt_iff₀ (by positivity)]
    nlinarith
  · ext x
    rw [Finset.mem_inv', hmem, hmem, hminv]
  · have h1 : ∑ x ∈ A⁻¹ * A, (m x : ℝ) ^ 2 ≤
        S.card * (A.card : ℝ) ^ 2 + A.card / (2 * K) * (A.card : ℝ) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (A⁻¹ * A)
        (fun x => (A.card : ℝ) / (2 * K) < m x)]
      refine add_le_add ?_ ?_
      · rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun x _ =>
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hmle x) 2
      · rw [← hsum1, Finset.mul_sum]
        refine (Finset.sum_le_sum (g := fun x => (A.card : ℝ) / (2 * K) * m x) fun x hx => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => by
            positivity)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (not_lt.1 (Finset.mem_filter.1 hx).2) (Nat.cast_nonneg _)
    have h2 := hsum2.trans h1
    have h3 : (A.card : ℝ) ^ 2 * A.card ≤ A.card ^ 2 * (2 * K * S.card) := by
      have e : (A.card : ℝ) ^ 3 / K = (A.card : ℝ) ^ 2 * A.card / (2 * K) +
          A.card / (2 * K) * (A.card : ℝ) ^ 2 := by field_simp; ring
      have : (A.card : ℝ) ^ 2 * A.card / (2 * K) ≤ S.card * (A.card : ℝ) ^ 2 := by linarith
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  · -- every element of `A S³ A⁻¹` is a product of four elements of `A A⁻¹` in many ways
    set Q := (A * A⁻¹) ×ˢ (A * A⁻¹) ×ˢ (A * A⁻¹) ×ˢ (A * A⁻¹) with hQ
    set π : G × G × G × G → G := fun y => y.1 * y.2.1 * y.2.2.1 * y.2.2.2 with hπ
    have hfib : ∀ x ∈ A * S ^ 3 * A⁻¹, ((A.card : ℝ) / (2 * K)) ^ 3 ≤
        ((Q.filter fun y => π y = x).card : ℝ) := by
      intro x hx
      obtain ⟨p, hp, c, hc, rfl⟩ := Finset.mem_mul.1 hx
      obtain ⟨a₀, ha₀, t, ht, rfl⟩ := Finset.mem_mul.1 hp
      rw [pow_succ, pow_two] at ht
      obtain ⟨t', ht', s₃, hs₃, rfl⟩ := Finset.mem_mul.1 ht
      obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_mul.1 ht'
      rw [hmem] at hs₁ hs₂ hs₃
      set F : G → Finset G := fun s => A.filter fun u => u * s ∈ A with hF
      have hcard : (((F s₁) ×ˢ (F s₂) ×ˢ (F s₃)).card : ℝ) = m s₁ * (m s₂ * m s₃) := by
        rw [Finset.card_product, Finset.card_product]; push_cast; rfl
      have h0 : (0 : ℝ) ≤ A.card / (2 * K) := by positivity
      calc ((A.card : ℝ) / (2 * K)) ^ 3
          = A.card / (2 * K) * (A.card / (2 * K) * (A.card / (2 * K))) := by ring
        _ ≤ m s₁ * (m s₂ * m s₃) := by gcongr
        _ = _ := hcard.symm
        _ ≤ _ := by
          refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun b =>
            (a₀ * b.1⁻¹, b.1 * s₁ * b.2.1⁻¹, b.2.1 * s₂ * b.2.2⁻¹, b.2.2 * s₃ * c)) ?_ ?_)
          · rintro ⟨b₁, b₂, b₃⟩ hb
            simp only [hF, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hb
            obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ := hb
            refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, ?_⟩)
            · simp only [hQ, Finset.mem_product]
              exact ⟨Finset.mul_mem_mul ha₀ (Finset.inv_mem_inv h1),
                Finset.mul_mem_mul h1' (Finset.inv_mem_inv h2),
                Finset.mul_mem_mul h2' (Finset.inv_mem_inv h3), Finset.mul_mem_mul h3' hc⟩
            · simp only [hπ]; group
          · rintro ⟨b₁, b₂, b₃⟩ _ ⟨b₁', b₂', b₃'⟩ _ h
            simp only [Prod.mk.injEq] at h
            obtain ⟨h1, h2, h3, -⟩ := h
            have e1 : b₁ = b₁' := inv_injective (mul_left_cancel h1)
            subst e1
            have e2 : b₂ = b₂' := inv_injective (mul_left_cancel h2)
            subst e2
            have e3 : b₃ = b₃' := inv_injective (mul_left_cancel h3)
            subst e3
            rfl
    have hQcard : (Q.card : ℝ) ≤ (K * A.card) ^ 4 := by
      calc (Q.card : ℝ) = ((A * A⁻¹).card : ℝ) ^ 4 := by
            rw [hQ]; simp only [Finset.card_product]; push_cast; ring
        _ ≤ _ := by gcongr
    have hcount : ((A * S ^ 3 * A⁻¹).card : ℝ) * ((A.card : ℝ) / (2 * K)) ^ 3 ≤
        (K * A.card) ^ 4 := by
      refine le_trans ?_ hQcard
      rw [← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ _ _ hfib).trans ?_
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact_mod_cast Finset.card_filter_le _ _
    have h3 : ((A.card : ℝ) ^ 3) * (A * S ^ 3 * A⁻¹).card ≤ A.card ^ 3 * (8 * K ^ 7 * A.card) := by
      have h4 := mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ (2 * K) ^ 3)
      calc ((A.card : ℝ) ^ 3) * (A * S ^ 3 * A⁻¹).card
          = (2 * K) ^ 3 * ((A * S ^ 3 * A⁻¹).card * ((A.card : ℝ) / (2 * K)) ^ 3) := by field_simp
        _ ≤ _ := h4
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 (by positivity)

/-- A set covered by at most `L` translates `f·H` has a large intersection with one of them. -/
lemma exists_translate {A F H : Finset G} {L : ℝ} (hA : A.Nonempty) (hF : (F.card : ℝ) ≤ L)
    (hcov : A ⊆ F * H) : ∃ x : G, (A.card : ℝ) ≤ L * (A ∩ ({x} * H)).card := by
  have hFne : F.Nonempty := by
    obtain ⟨u, hu⟩ := hA
    obtain ⟨f, hf, -⟩ := Finset.mem_mul.1 (hcov hu)
    exact ⟨f, hf⟩
  have hF0 : (0 : ℝ) < F.card := by exact_mod_cast hFne.card_pos
  have h1 : (A.card : ℝ) ≤ ∑ x ∈ F, ((A ∩ ({x} * H)).card : ℝ) := by
    have : A ⊆ F.biUnion fun x => A ∩ ({x} * H) := by
      intro u hu
      obtain ⟨f, hf, w, hw, rfl⟩ := Finset.mem_mul.1 (hcov hu)
      exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_inter.2
        ⟨hu, Finset.mul_mem_mul (Finset.mem_singleton_self f) hw⟩⟩
    exact_mod_cast (Finset.card_le_card this).trans Finset.card_biUnion_le
  obtain ⟨x, -, hx⟩ : ∃ x ∈ F, (A.card : ℝ) / F.card ≤ ((A ∩ ({x} * H)).card : ℝ) := by
    refine Finset.exists_le_of_sum_le hFne ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hF0.ne']
    exact h1
  refine ⟨x, ?_⟩
  rw [div_le_iff₀ hF0] at hx
  calc (A.card : ℝ) ≤ (A ∩ ({x} * H)).card * F.card := hx
    _ ≤ (A ∩ ({x} * H)).card * L := by gcongr
    _ = _ := mul_comm _ _

end BSG

open BSG

/-- **Tao's theorem** [Tao08, Thm. 5.4, (i)⇒(iv)], for finite sets, with the constants of the proof:
`Λ = 2^1141 K^432`. -/
theorem tao_bsg {G : Type*} [Group G] [DecidableEq G] {K : ℝ} (hK : 1 ≤ K) {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) {s : ℝ} (hs : 0 < s) (hsq : s ^ 2 = A.card * B.card)
    (hE : s ^ 3 / K ≤ (Eₘ[A, B] : ℝ)) :
    ∃ H : Finset G, IsApproxGroup (2 ^ 1141 * K ^ 432) H ∧
      (H.card : ℝ) ≤ 2 ^ 1141 * K ^ 432 * s ∧
      ∃ x y : G, (A.card : ℝ) ≤ 2 ^ 1141 * K ^ 432 * (A ∩ ({x} * H)).card ∧
        (B.card : ℝ) ≤ 2 ^ 1141 * K ^ 432 * (B ∩ (H * {y})).card := by
  have hK0 : 0 < K := by linarith
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  -- the sizes of `A` and `B` are comparable
  have hle : ∀ a b : ℝ, 0 < a → 0 < b → s ^ 2 = a * b → s ^ 3 / K ≤ a * b ^ 2 → a ≤ K * s := by
    intro a b ha hb hab h
    rw [div_le_iff₀ hK0] at h
    have h1 : s ^ 2 * s ≤ s ^ 2 * (K * b) := by
      calc s ^ 2 * s = s ^ 3 := by ring
        _ ≤ a * b ^ 2 * K := h
        _ = (a * b) * (K * b) := by ring
        _ = _ := by rw [hab]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    have h3 : b * a ≤ b * (K * s) := by
      calc b * a = s * s := by rw [← sq, hab, mul_comm]
        _ ≤ s * (K * b) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hb
  have hE1 : (Eₘ[A, B] : ℝ) ≤ A.card * (B.card : ℝ) ^ 2 := by
    have : Eₘ[A, B] ≤ (A ×ˢ B ×ˢ B).card := by
      refine Finset.card_le_card_of_injOn (fun z => (z.1.1, z.2.1, z.2.2)) ?_ ?_
      · rintro ⟨⟨p, q⟩, u, v⟩ hz
        have := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1
        simp only [Finset.mem_product] at this
        simp [this.1.1, this.2.1, this.2.2]
      · rintro ⟨⟨p, q⟩, u, v⟩ hz ⟨⟨p', q'⟩, u', v'⟩ hz' h
        have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz')).2
        simp only [Prod.mk.injEq] at h h1 h2
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [mul_right_cancel (h1.symm.trans h2)]
    rw [Finset.card_product, Finset.card_product, ← sq] at this
    exact_mod_cast this
  have hE2 : (Eₘ[A, B] : ℝ) ≤ B.card * (A.card : ℝ) ^ 2 := by
    have : Eₘ[A, B] ≤ (B ×ˢ A ×ˢ A).card := by
      refine Finset.card_le_card_of_injOn (fun z => (z.2.1, z.1.1, z.1.2)) ?_ ?_
      · rintro ⟨⟨p, q⟩, u, v⟩ hz
        have := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1
        simp only [Finset.mem_product] at this
        simp [this.1.1, this.1.2, this.2.1]
      · rintro ⟨⟨p, q⟩, u, v⟩ hz ⟨⟨p', q'⟩, u', v'⟩ hz' h
        have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz')).2
        simp only [Prod.mk.injEq] at h h1 h2
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [mul_left_cancel (h1.symm.trans h2)]
    rw [Finset.card_product, Finset.card_product, ← sq] at this
    exact_mod_cast this
  have has : (A.card : ℝ) ≤ K * s := hle _ _ ha hb hsq (hE.trans hE1)
  have hbs : (B.card : ℝ) ≤ K * s := hle _ _ hb ha (by rw [hsq, mul_comm]) (hE.trans hE2)
  have hsa : s ≤ K * A.card := by
    have h1 : s * s ≤ s * (K * A.card) := by
      calc s * s = A.card * B.card := by rw [← sq, hsq]
        _ ≤ A.card * (K * s) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 hs
  obtain ⟨A₁, hA₁, B₁, hB₁, hcA, hcB, hAB⟩ := bsg hK hA hB hs hsq hE
  have ha₁ : (0 : ℝ) < A₁.card := by
    by_contra h
    rw [le_antisymm (not_lt.1 h) (Nat.cast_nonneg _), mul_zero] at hcA; linarith
  have hb₁ : (0 : ℝ) < B₁.card := by
    by_contra h
    rw [le_antisymm (not_lt.1 h) (Nat.cast_nonneg _), mul_zero] at hcB; linarith
  have hA₁ne : A₁.Nonempty := Finset.card_pos.1 (by exact_mod_cast ha₁)
  have hB₁ne : B₁.Nonempty := Finset.card_pos.1 (by exact_mod_cast hb₁)
  have hA₁le : (A₁.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hA₁
  -- the doubling of `A₁`
  set K₂ : ℝ := 2 ^ 47 * K ^ 18 with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  have hdoub : ((A₁ * A₁⁻¹).card : ℝ) ≤ K₂ * A₁.card := by
    have h1 : ((A₁ * A₁⁻¹).card : ℝ) * B₁.card ≤ (A₁ * B₁).card * (A₁ * B₁).card := by
      exact_mod_cast ruzsa_triangle_inequality_mulInv_mul_mul A₁ B₁ A₁
    have h2 : (B.card : ℝ) * (A₁ * A₁⁻¹).card ≤ B.card * (K₂ * A₁.card) := by
      calc (B.card : ℝ) * (A₁ * A₁⁻¹).card ≤ 8 * K * B₁.card * (A₁ * A₁⁻¹).card := by gcongr
        _ = 8 * K * ((A₁ * A₁⁻¹).card * B₁.card) := by ring
        _ ≤ 8 * K * ((A₁ * B₁).card * (A₁ * B₁).card) := by gcongr
        _ ≤ 8 * K * ((2 ^ 20 * K ^ 8 * s) * (2 ^ 20 * K ^ 8 * s)) := by gcongr
        _ = 2 ^ 43 * K ^ 17 * s ^ 2 := by ring
        _ = 2 ^ 43 * K ^ 17 * (A.card * B.card) := by rw [hsq]
        _ ≤ 2 ^ 43 * K ^ 17 * (16 * K * A₁.card * B.card) := by gcongr
        _ = _ := by rw [hK₂]; ring
    exact le_of_mul_le_mul_left h2 hb
  obtain ⟨S, hS1, hSinv, hScard, hS3⟩ := exists_symmetric hA₁ne hK₂0 hdoub
  have hSne : S.Nonempty := ⟨1, hS1⟩
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  set K₃ : ℝ := 16 * K₂ ^ 8 with hK₃
  have hK₂1 : 1 ≤ K₂ := by
    rw [hK₂]; exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)
  have h16 : 8 * K₂ ^ 7 * A₁.card ≤ K₃ * S.card := by
    calc 8 * K₂ ^ 7 * A₁.card ≤ 8 * K₂ ^ 7 * (2 * K₂ * S.card) := by gcongr
      _ = _ := by rw [hK₃]; ring
  have htrip : ((S ^ 3).card : ℝ) ≤ 8 * K₂ ^ 7 * A₁.card := by
    refine le_trans (Nat.cast_le.2 ?_) hS3
    exact (Finset.card_le_card_mul_left hA₁ne).trans (Finset.card_le_card_mul_right hA₁ne.inv)
  have hAS : ((A₁ * S).card : ℝ) ≤ 8 * K₂ ^ 7 * A₁.card := by
    refine le_trans (Nat.cast_le.2 ?_) hS3
    refine (Finset.card_le_card (Finset.mul_subset_mul_left ?_)).trans
      (Finset.card_le_card_mul_right hA₁ne.inv)
    simpa using Finset.pow_subset_pow_right hS1 (show 1 ≤ 3 by norm_num)
  have hSdiv : S / S = S ^ 2 := by rw [div_eq_mul_inv, hSinv, sq]
  have hΛ : 2 * K₃ ^ 3 = 2 ^ 1141 * K ^ 432 := by
    rw [hK₃, hK₂]
    have e : (2 : ℝ) ^ 1141 = 2 * (2 ^ 4 * (2 ^ 47) ^ 8) ^ 3 := by
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_succ']
    rw [e, show (16 : ℝ) = 2 ^ 4 by norm_num]; ring
  have hK₃1 : 1 ≤ K₃ := by rw [hK₃]; nlinarith [one_le_pow₀ hK₂1 (n := 8)]
  have hK₃Λ : K₃ ≤ 2 * K₃ ^ 3 := by nlinarith [pow_le_pow_right₀ hK₃1 (show 1 ≤ 3 by norm_num)]
  rw [← hΛ]
  refine ⟨S ^ 2, ⟨hSne.pow, ?_, ?_⟩, ?_, ?_⟩
  · rw [← inv_pow, hSinv]
  · -- the approximate group
    have h5 := small_pow_of_small_tripling (m := 5) (by norm_num) (htrip.trans h16) hSinv
    obtain ⟨F, hF, hFcard, hcov⟩ := ruzsa_covering_mul (A := S ^ 4) (K := K₃ ^ 3) hSne (by
      rw [← pow_succ]; exact h5)
    have e4 : S ^ 4 = S ^ 2 * S ^ 2 := by rw [← pow_add]
    rw [hSdiv] at hcov
    rw [← e4]
    refine ⟨F ∪ F⁻¹, by
      ext z; simp only [Finset.mem_inv', Finset.mem_union, inv_inv]; exact or_comm, ?_, ?_,
      hcov.trans (Finset.mul_subset_mul_right Finset.subset_union_left)⟩
    · refine Finset.union_subset hF ?_
      have := Finset.inv_subset_inv hF
      rwa [← inv_pow, hSinv] at this
    · have : ((F ∪ F⁻¹).card : ℝ) ≤ F.card + F.card := by
        have := Finset.card_union_le F F⁻¹
        rw [Finset.card_inv] at this
        exact_mod_cast this
      linarith
  · -- the size
    have h1 : ((S ^ 2).card : ℝ) ≤ (S ^ 3).card :=
      Nat.cast_le.2 (Finset.card_le_card (Finset.pow_subset_pow_right hS1 (by norm_num)))
    have h2 : 8 * K₂ ^ 7 * K ≤ K₃ := by
      have h3 : K ≤ K₂ := by
        calc K = 1 * K ^ 1 := by ring
          _ ≤ 2 ^ 47 * K ^ 18 := by gcongr <;> norm_num
      calc 8 * K₂ ^ 7 * K ≤ 16 * K₂ ^ 7 * K₂ := by gcongr; norm_num
        _ = _ := by rw [hK₃]; ring
    calc ((S ^ 2).card : ℝ) ≤ 8 * K₂ ^ 7 * A₁.card := h1.trans htrip
      _ ≤ 8 * K₂ ^ 7 * (K * s) := by gcongr; exact hA₁le.trans has
      _ = 8 * K₂ ^ 7 * K * s := by ring
      _ ≤ 2 * K₃ ^ 3 * s := mul_le_mul_of_nonneg_right (h2.trans hK₃Λ) hs.le
  · -- the translates
    have hKK₂ : 2 ^ 47 * K ^ 11 ≤ K₂ := by rw [hK₂]; gcongr; norm_num
    obtain ⟨F, -, hFcard, hcov⟩ := ruzsa_covering_mul hSne (hAS.trans h16)
    rw [hSdiv] at hcov
    obtain ⟨x, hx⟩ := exists_translate hA₁ne hFcard hcov
    have hBS : ((B₁⁻¹ * S).card : ℝ) ≤ 2 ^ 28 * K ^ 10 * K₂ ^ 8 * S.card := by
      have h1 : ((B₁⁻¹ * S).card : ℝ) = (S * B₁).card := by
        rw [← Finset.card_inv (S * B₁), mul_inv_rev, hSinv]
      have h2 : (A₁.card : ℝ) * (S * B₁).card ≤ (A₁ * S).card * (A₁ * B₁).card := by
        have := ruzsa_triangle_inequality_invMul_mul_mul S A₁ B₁
        rw [hSinv] at this
        exact_mod_cast this
      rw [h1]
      have h3 : (A₁.card : ℝ) * (S * B₁).card ≤
          A₁.card * (2 ^ 28 * K ^ 10 * K₂ ^ 8 * S.card) := by
        calc _ ≤ _ := h2
          _ ≤ (8 * K₂ ^ 7 * A₁.card) * (2 ^ 20 * K ^ 8 * s) := by gcongr
          _ ≤ (8 * K₂ ^ 7 * A₁.card) * (2 ^ 20 * K ^ 8 * (K * (16 * K * (2 * K₂ * S.card)))) := by
              gcongr
              exact hsa.trans (by gcongr; exact hcA.trans (by gcongr))
          _ = _ := by ring
      exact le_of_mul_le_mul_left h3 ha₁
    obtain ⟨F', -, hFcard', hcov'⟩ := ruzsa_covering_mul hSne hBS
    rw [hSdiv] at hcov'
    obtain ⟨y, hy⟩ := exists_translate hB₁ne.inv hFcard' hcov'
    refine ⟨x, y⁻¹, ?_, ?_⟩
    · have hsub : ((A₁ ∩ ({x} * S ^ 2)).card : ℝ) ≤ (A ∩ ({x} * S ^ 2)).card :=
        Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_inter_right hA₁))
      have h16K : 16 * K ≤ K₃ := by
        have h3 : K ≤ K₂ ^ 8 := by
          calc K = 1 * K ^ 1 := by ring
            _ ≤ 2 ^ 47 * K ^ 18 := by gcongr <;> norm_num
            _ = K₂ ^ 1 := by rw [hK₂, pow_one]
            _ ≤ K₂ ^ 8 := pow_le_pow_right₀ hK₂1 (by norm_num)
        rw [hK₃]; gcongr
      calc (A.card : ℝ) ≤ 16 * K * A₁.card := hcA
        _ ≤ K₃ * (K₃ * (A ∩ ({x} * S ^ 2)).card) := by
            gcongr
            exact hx.trans (by gcongr)
        _ = K₃ ^ 2 * (A ∩ ({x} * S ^ 2)).card := by ring
        _ ≤ 2 * K₃ ^ 3 * (A ∩ ({x} * S ^ 2)).card := by
            gcongr
            nlinarith [pow_le_pow_right₀ hK₃1 (show 2 ≤ 3 by norm_num), sq_nonneg K₃]
    · have hinter : ((B₁⁻¹ ∩ ({y} * S ^ 2)).card : ℝ) ≤ (B ∩ (S ^ 2 * {y⁻¹})).card := by
        rw [← Finset.card_inv (B ∩ (S ^ 2 * {y⁻¹}))]
        refine Nat.cast_le.2 (Finset.card_le_card ?_)
        intro z hz
        obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hz
        obtain ⟨y', hy', w, hw, rfl⟩ := Finset.mem_mul.1 h2
        obtain rfl := Finset.mem_singleton.1 hy'
        refine Finset.mem_inv'.2 (Finset.mem_inter.2 ⟨hB₁ (Finset.mem_inv'.1 h1), ?_⟩)
        rw [mul_inv_rev]
        refine Finset.mul_mem_mul ?_ (Finset.mem_singleton_self _)
        rw [← hSinv, inv_pow]
        exact Finset.inv_mem_inv hw
      rw [Finset.card_inv] at hy
      have hfin : 8 * K * (2 ^ 28 * K ^ 10 * K₂ ^ 8) ≤ 2 * K₃ ^ 3 := by
        calc 8 * K * (2 ^ 28 * K ^ 10 * K₂ ^ 8) = 2 ^ 31 * K ^ 11 * K₂ ^ 8 := by ring
          _ ≤ 2 ^ 47 * K ^ 11 * K₂ ^ 8 := by gcongr <;> norm_num
          _ ≤ K₂ * K₂ ^ 8 := by gcongr
          _ = 1 * K₂ ^ 9 := by ring
          _ ≤ 2 * 16 ^ 3 * K₂ ^ 24 := by
              gcongr
              · norm_num
              · norm_num
          _ = _ := by rw [hK₃]; ring
      calc (B.card : ℝ) ≤ 8 * K * B₁.card := hcB
        _ ≤ 8 * K * (2 ^ 28 * K ^ 10 * K₂ ^ 8 * (B ∩ (S ^ 2 * {y⁻¹})).card) := by
            gcongr
            exact hy.trans (by gcongr)
        _ = 8 * K * (2 ^ 28 * K ^ 10 * K₂ ^ 8) * (B ∩ (S ^ 2 * {y⁻¹})).card := by ring
        _ ≤ _ := by gcongr

/-- The constant of (T1). Any larger number would also do. -/
noncomputable def cTao : ℝ := 2 ^ 1141

lemma cTao_eq : 2 ^ 1141 = cTao := by with_unfolding_all rfl

lemma one_le_cTao : 1 ≤ cTao := by
  rw [← cTao_eq]; exact one_le_pow₀ (by norm_num)

attribute [irreducible] cTao

/-- **(T1) holds**, with `c_T = 2^1141`. -/
theorem taoBSG.{u} : TaoBSG.{u} cTao := by
  intro G _ _ lam hlam A B hA hB hE
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hlam0 : 0 < lam := by linarith
  set s : ℝ := (A.card : ℝ) ^ (1 / 2 : ℝ) * (B.card : ℝ) ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hhalf : ∀ x : ℝ, 0 < x → (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have h32 : ∀ x : ℝ, 0 < x → (x ^ (1 / 2 : ℝ)) ^ 3 = x ^ (3 / 2 : ℝ) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hsq : s ^ 2 = A.card * B.card := by rw [hs, mul_pow, hhalf _ ha, hhalf _ hb]
  obtain ⟨H, ⟨h1, h2, X, h3, h4, h5, h6⟩, h7, x, y, h8, h9⟩ := tao_bsg hlam hA hB hs0 hsq (by
    rw [hs, mul_pow, h32 _ ha, h32 _ hb]; exact hE)
  have hcT : (2 : ℝ) ^ 1141 = cTao := cTao_eq
  rw [hcT] at h5 h7 h8 h9
  have hΛ : cTao * lam ^ 432 ≤ cTao * lam ^ cTao := by
    have h432 : (432 : ℝ) ≤ cTao := by
      calc (432 : ℝ) ≤ 2 ^ 9 := by norm_num
        _ ≤ 2 ^ 1141 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ = cTao := hcT
    have : lam ^ 432 ≤ lam ^ cTao := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlam (by exact_mod_cast h432)
    exact mul_le_mul_of_nonneg_left this (zero_le_one.trans one_le_cTao)
  have hΛ0 : 0 < cTao * lam ^ cTao :=
    mul_pos (zero_lt_one.trans_le one_le_cTao) (Real.rpow_pos_of_pos hlam0 _)
  refine ⟨H, ⟨h1, h2, X, h3, h4, h5.trans hΛ, h6⟩, ?_, x, y, ?_, ?_⟩
  · rw [mul_assoc, ← hs]
    exact h7.trans (mul_le_mul_of_nonneg_right hΛ hs0.le)
  · rw [div_le_iff₀ hΛ0, mul_comm]
    exact h8.trans (mul_le_mul_of_nonneg_right hΛ (Nat.cast_nonneg _))
  · rw [div_le_iff₀ hΛ0, mul_comm]
    exact h9.trans (mul_le_mul_of_nonneg_right hΛ (Nat.cast_nonneg _))

end Explicit

end Cnmc
