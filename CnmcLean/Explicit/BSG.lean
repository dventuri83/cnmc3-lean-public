/-
# The Balog–Szemerédi–Gowers step of Tao's theorem, for finite sets in any group
(App. A.3; [Tao08, Lemma 5.1 and Theorem 5.2])
-/
import Mathlib

open Finset
open scoped Pointwise Combinatorics.Additive

namespace Cnmc

namespace Explicit

namespace BSG

/-- [Tao08, Lemma 5.1], as a statement on a bipartite graph `P` between `A` and `B` of density at
least `δ`: some `A' ⊆ A` is large, and all but an `ε`-fraction of the pairs of `A' × A'` have many
common neighbours. -/
lemma exists_connected {ι κ : Type*} (A : Finset ι) (B : Finset κ) (P : ι → κ → Prop)
    [∀ u v, Decidable (P u v)] {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hB : B.Nonempty)
    (hP : δ * A.card * B.card ≤ (((A ×ˢ B).filter fun z => P z.1 z.2).card : ℝ)) :
    ∃ A' ⊆ A, δ ^ 2 / 2 * (A.card : ℝ) ^ 2 ≤ (A'.card : ℝ) ^ 2 ∧
      (((A' ×ˢ A').filter fun z => ((B.filter fun v => P z.1 v ∧ P z.2 v).card : ℝ) ≤
        ε * (δ ^ 2 / 2) * B.card).card : ℝ) ≤ ε * (A'.card : ℝ) ^ 2 := by
  classical
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  set N : ι × ι → ℝ := fun z => ((B.filter fun v => P z.1 v ∧ P z.2 v).card : ℝ) with hN
  set T : ℝ := ε * (δ ^ 2 / 2) * B.card with hT
  set S : κ → Finset ι := fun v => A.filter fun u => P u v with hS
  set bad : κ → ℝ := fun v => (((S v ×ˢ S v).filter fun z => N z ≤ T).card : ℝ) with hbad
  -- the first sum
  have h1 : ((A ×ˢ B).filter fun z => P z.1 z.2).card = ∑ v ∈ B, (S v).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
  have h2 : δ ^ 2 * (A.card : ℝ) ^ 2 * B.card ≤ ∑ v ∈ B, ((S v).card : ℝ) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := B) (f := fun v => ((S v).card : ℝ))
    have h3 : δ * A.card * B.card ≤ ∑ v ∈ B, ((S v).card : ℝ) := by
      rw [h1] at hP; exact_mod_cast hP
    have h4 : (δ * A.card * B.card) ^ 2 ≤ (∑ v ∈ B, ((S v).card : ℝ)) ^ 2 := by gcongr
    have h5 : (B.card : ℝ) * (δ ^ 2 * (A.card : ℝ) ^ 2 * B.card) ≤
        B.card * ∑ v ∈ B, ((S v).card : ℝ) ^ 2 := by
      calc _ = (δ * A.card * B.card) ^ 2 := by ring
        _ ≤ _ := h4.trans hcs
    exact le_of_mul_le_mul_left h5 hb
  -- the bad pairs
  have h6 : ∑ v ∈ B, bad v ≤ (A.card : ℝ) ^ 2 * T := by
    have e : ∑ v ∈ B, bad v = ∑ z ∈ (A ×ˢ A).filter (fun z => N z ≤ T), N z := by
      have e1 : ∀ v, bad v = ∑ z ∈ (A ×ˢ A).filter (fun z => N z ≤ T),
          if P z.1 v ∧ P z.2 v then (1 : ℝ) else 0 := by
        intro v
        rw [Finset.sum_boole]
        simp only [hbad]
        congr 2
        ext z
        simp only [hS, Finset.mem_filter, Finset.mem_product]
        tauto
      rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_boole]
    rw [e]
    calc _ ≤ ∑ _z ∈ (A ×ˢ A).filter (fun z => N z ≤ T), T :=
          Finset.sum_le_sum fun z hz => (Finset.mem_filter.1 hz).2
      _ = (((A ×ˢ A).filter (fun z => N z ≤ T)).card : ℝ) * T := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) ^ 2 * T := by
          gcongr
          rw [sq]; exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_product _ _).le
  -- averaging
  obtain ⟨v, -, hv⟩ : ∃ v ∈ B, δ ^ 2 / 2 * (A.card : ℝ) ^ 2 ≤ ((S v).card : ℝ) ^ 2 - bad v / ε := by
    refine Finset.exists_le_of_sum_le hB ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib, ← Finset.sum_div]
    have h7 : (∑ v ∈ B, bad v) / ε ≤ (A.card : ℝ) ^ 2 * (δ ^ 2 / 2) * B.card := by
      rw [div_le_iff₀ hε]
      calc _ ≤ _ := h6
        _ = _ := by rw [hT]; ring
    nlinarith
  have hbad0 : 0 ≤ bad v := Nat.cast_nonneg _
  refine ⟨S v, Finset.filter_subset _ _, ?_, ?_⟩
  · have : 0 ≤ bad v / ε := by positivity
    linarith
  · have h8 : bad v / ε ≤ ((S v).card : ℝ) ^ 2 := by
      have : 0 ≤ δ ^ 2 / 2 * (A.card : ℝ) ^ 2 := by positivity
      linarith
    rw [div_le_iff₀ hε] at h8
    linarith

variable {G : Type*} [Group G] [DecidableEq G]

/-- Step 1: the popular products `C`. -/
lemma popular {A B : Finset G} {K s : ℝ} (hK : 1 ≤ K) (hs : 0 < s)
    (hsq : s ^ 2 = A.card * B.card) (hE : s ^ 3 / K ≤ (Eₘ[A, B] : ℝ)) :
    ∃ C : Finset G, (C.card : ℝ) ≤ 2 * K * s ∧
      (A.card : ℝ) * B.card / (2 * K) ≤
        (((A ×ˢ B).filter fun z => z.1 * z.2 ∈ C).card : ℝ) := by
  set r : G → ℝ := fun x => (((A ×ˢ B).filter fun z => z.1 * z.2 = x).card : ℝ) with hr
  have hr0 : ∀ x, 0 ≤ r x := fun x => Nat.cast_nonneg _
  have hK0 : 0 < K := by linarith
  have hsum : ∑ x ∈ A * B, r x = s ^ 2 := by
    rw [hsq]
    simp only [hr]
    rw [← Nat.cast_sum, ← Nat.cast_mul, ← Finset.card_product]
    congr 1
    exact (Finset.card_eq_sum_card_fiberwise fun z hz =>
      Finset.mul_mem_mul (Finset.mem_product.1 hz).1 (Finset.mem_product.1 hz).2).symm
  have hrs : ∀ x, r x ≤ s := by
    intro x
    have ha : r x ≤ A.card := by
      simp only [hr]
      refine Nat.cast_le.2 (Finset.card_le_card_of_injOn Prod.fst ?_ ?_)
      · intro z hz; exact (Finset.mem_product.1 (Finset.mem_filter.1 hz).1).1
      · rintro ⟨u, v⟩ hz ⟨u', v'⟩ hz' (h : u = u')
        have e1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
        have e2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz')).2
        subst h
        exact Prod.ext rfl (mul_left_cancel (e1.trans e2.symm))
    have hb : r x ≤ B.card := by
      simp only [hr]
      refine Nat.cast_le.2 (Finset.card_le_card_of_injOn Prod.snd ?_ ?_)
      · intro z hz; exact (Finset.mem_product.1 (Finset.mem_filter.1 hz).1).2
      · rintro ⟨u, v⟩ hz ⟨u', v'⟩ hz' (h : v = v')
        have e1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
        have e2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz')).2
        subst h
        exact Prod.ext (mul_right_cancel (e1.trans e2.symm)) rfl
    refine le_of_sq_le_sq ?_ hs.le
    rw [hsq, sq]
    exact mul_le_mul ha hb (hr0 x) (Nat.cast_nonneg _)
  have hE' : s ^ 3 / K ≤ ∑ x ∈ A * B, r x ^ 2 := by
    refine hE.trans (le_of_eq ?_)
    rw [mulEnergy_eq_sum_sq']; push_cast; rfl
  set C := (A * B).filter fun x => s / (2 * K) < r x with hC
  have hCsub : C ⊆ A * B := Finset.filter_subset _ _
  refine ⟨C, ?_, ?_⟩
  · have h1 : (C.card : ℝ) * (s / (2 * K)) ≤ s ^ 2 := by
      rw [← hsum, ← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2.le).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hCsub fun x _ _ => hr0 x)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h1
    have : s * C.card ≤ s * (2 * K * s) := by nlinarith
    exact le_of_mul_le_mul_left this hs
  · have h2 : (((A ×ˢ B).filter fun z => z.1 * z.2 ∈ C).card : ℝ) = ∑ x ∈ C, r x := by
      simp only [hr]
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
    rw [h2, ← hsq]
    have h3 : ∑ x ∈ A * B, r x ^ 2 ≤ s * ∑ x ∈ C, r x + s / (2 * K) * s ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (A * B) (fun x => s / (2 * K) < r x)]
      refine add_le_add ?_ ?_
      · rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hrs x) (hr0 x)
      · rw [← hsum, Finset.mul_sum]
        refine (Finset.sum_le_sum (g := fun x => s / (2 * K) * r x) fun x hx => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
            mul_nonneg (by positivity) (hr0 x))
        rw [sq]
        exact mul_le_mul_of_nonneg_right (not_lt.1 (Finset.mem_filter.1 hx).2) (hr0 x)
    have h4 : s ^ 3 / K = s * (s ^ 2 / (2 * K)) + s / (2 * K) * s ^ 2 := by field_simp; ring
    have h5 : s * (s ^ 2 / (2 * K)) ≤ s * ∑ x ∈ C, r x := by linarith
    exact le_of_mul_le_mul_left h5 hs

/-- **Balog–Szemerédi–Gowers** [Tao08, Theorem 5.2], with explicit constants. -/
theorem bsg {A B : Finset G} {K s : ℝ} (hK : 1 ≤ K) (hA : A.Nonempty) (hB : B.Nonempty)
    (hs : 0 < s) (hsq : s ^ 2 = A.card * B.card) (hE : s ^ 3 / K ≤ (Eₘ[A, B] : ℝ)) :
    ∃ A₁ ⊆ A, ∃ B₁ ⊆ B, (A.card : ℝ) ≤ 16 * K * A₁.card ∧ (B.card : ℝ) ≤ 8 * K * B₁.card ∧
      ((A₁ * B₁).card : ℝ) ≤ 2 ^ 20 * K ^ 8 * s := by
  have hK0 : 0 < K := by linarith
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  obtain ⟨C, hC, hpairs⟩ := popular hK hs hsq hE
  -- the vertices of large degree
  set A' := A.filter fun u => (B.card : ℝ) / (4 * K) <
    ((B.filter fun v => u * v ∈ C).card : ℝ) with hA'
  have hsplit : ∀ X : Finset G, (((X ×ˢ B).filter fun z => z.1 * z.2 ∈ C).card : ℝ) =
      ∑ u ∈ X, ((B.filter fun v => u * v ∈ C).card : ℝ) := by
    intro X
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_boole]
  have hA'pairs : (A.card : ℝ) * B.card / (4 * K) ≤
      (((A' ×ˢ B).filter fun z => z.1 * z.2 ∈ C).card : ℝ) := by
    rw [hsplit] at hpairs ⊢
    rw [← Finset.sum_filter_add_sum_filter_not A (fun u => (B.card : ℝ) / (4 * K) <
      ((B.filter fun v => u * v ∈ C).card : ℝ))] at hpairs
    have h1 : ∑ u ∈ A.filter (fun u => ¬ (B.card : ℝ) / (4 * K) <
        ((B.filter fun v => u * v ∈ C).card : ℝ)), ((B.filter fun v => u * v ∈ C).card : ℝ) ≤
        A.card * (B.card / (4 * K)) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun u hu =>
        not_lt.1 (Finset.mem_filter.1 hu).2).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      exact Finset.filter_subset _ _
    have h2 : (A.card : ℝ) * B.card / (2 * K) = A.card * B.card / (4 * K) +
        A.card * (B.card / (4 * K)) := by field_simp; ring
    linarith
  have hA'0 : (0 : ℝ) < A'.card := by
    rcases Nat.eq_zero_or_pos A'.card with h | h
    · rw [Finset.card_eq_zero.1 h] at hA'pairs
      simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
        at hA'pairs
      have : 0 < (A.card : ℝ) * B.card / (4 * K) := by positivity
      linarith
    · exact_mod_cast h
  have hA'le : (A'.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_filter_le _ _
  set δ : ℝ := A.card / (4 * K * A'.card) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδA : δ * A'.card = A.card / (4 * K) := by rw [hδ]; field_simp
  have hδK : 1 / (4 * K) ≤ δ := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set ε : ℝ := 1 / (32 * K) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨A₂, hA₂, hsize, hbadpairs⟩ := exists_connected A' B (fun u v => u * v ∈ C) hδ0 hε0 hB (by
    rw [hδA]; refine le_trans (le_of_eq ?_) hA'pairs; ring)
  have hA₂size : (A.card : ℝ) ≤ 8 * K * A₂.card := by
    have h1 : (A.card / (8 * K) : ℝ) ^ 2 ≤ (A₂.card : ℝ) ^ 2 := by
      refine le_trans ?_ hsize
      have : δ ^ 2 / 2 * (A'.card : ℝ) ^ 2 = (δ * A'.card) ^ 2 / 2 := by ring
      rw [this, hδA, div_pow, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (A.card : ℝ) ^ 2 * K ^ 2 := by positivity
      nlinarith
    have h2 := le_of_sq_le_sq h1 (Nat.cast_nonneg _)
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hA₂0 : (0 : ℝ) < A₂.card := by
    by_contra h
    have h0 : (A₂.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hA₂size; linarith
  -- the set `D` of the differences of the good pairs
  set bad : G × G → Prop := fun z => ((B.filter fun v => z.1 * v ∈ C ∧ z.2 * v ∈ C).card : ℝ) ≤
    ε * (δ ^ 2 / 2) * B.card with hbad
  have : DecidablePred bad := Classical.decPred _
  have hbadpairs' : (((A₂ ×ˢ A₂).filter bad).card : ℝ) ≤ ε * (A₂.card : ℝ) ^ 2 := by
    convert hbadpairs
  set D := ((A₂ ×ˢ A₂).filter fun z => ¬ bad z).image fun z => z.1 * z.2⁻¹ with hD
  have hDcard : (D.card : ℝ) ≤ 4096 * K ^ 5 * A.card := by
    have h1 : (D.card : ℝ) * (ε * (δ ^ 2 / 2) * B.card) ≤ (C.card : ℝ) ^ 2 := by
      have h2 : ((C ×ˢ C).card : ℝ) = (C.card : ℝ) ^ 2 := by rw [Finset.card_product]; push_cast; ring
      rw [← h2, ← nsmul_eq_mul]
      have h3 : ∑ d ∈ D, (((C ×ˢ C).filter fun z => z.1 * z.2⁻¹ = d).card : ℝ) ≤
          ((C ×ˢ C).card : ℝ) := by
        rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
        exact_mod_cast Finset.card_filter_le _ _
      refine le_trans (Finset.card_nsmul_le_sum _ _ _ fun d hd => ?_) h3
      obtain ⟨⟨u, u'⟩, hz, rfl⟩ := Finset.mem_image.1 hd
      have hgood := (Finset.mem_filter.1 hz).2
      refine (not_le.1 hgood).le.trans (Nat.cast_le.2 ?_)
      refine Finset.card_le_card_of_injOn (fun v => (u * v, u' * v)) ?_ ?_
      · intro v hv
        obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, by simp⟩)
      · intro v _ v' _ h
        exact mul_left_cancel (Prod.ext_iff.1 h).1
    have h4 : (C.card : ℝ) ^ 2 ≤ 4 * K ^ 2 * (A.card * B.card) := by
      calc (C.card : ℝ) ^ 2 ≤ (2 * K * s) ^ 2 := by gcongr
        _ = 4 * K ^ 2 * s ^ 2 := by ring
        _ = _ := by rw [hsq]
    have h5 : 1 / (1024 * K ^ 3) * B.card ≤ ε * (δ ^ 2 / 2) * B.card := by
      gcongr
      have : (1 / (4 * K)) ^ 2 ≤ δ ^ 2 := by gcongr
      calc 1 / (1024 * K ^ 3) = 1 / (32 * K) * ((1 / (4 * K)) ^ 2 / 2) := by field_simp; norm_num
        _ ≤ _ := by rw [hε]; gcongr
    have h6 : (D.card : ℝ) * (1 / (1024 * K ^ 3) * B.card) ≤ 4 * K ^ 2 * (A.card * B.card) :=
      (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans (h1.trans h4)
    have h7 : (B.card : ℝ) * D.card ≤ B.card * (4096 * K ^ 5 * A.card) := by
      have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 1024 * K ^ 3)
      calc (B.card : ℝ) * D.card
          = 1024 * K ^ 3 * (D.card * (1 / (1024 * K ^ 3) * B.card)) := by field_simp
        _ ≤ _ := h8
        _ = _ := by ring
    exact le_of_mul_le_mul_left h7 hb
  -- the two subsets
  set A₁ := A₂.filter fun u => ((A₂.filter fun u' => bad (u, u')).card : ℝ) ≤
    A₂.card / (16 * K) with hA₁
  set B₁ := B.filter fun v => (A₂.card : ℝ) / (8 * K) <
    ((A₂.filter fun u => u * v ∈ C).card : ℝ) with hB₁
  have hA₁size : (A₂.card : ℝ) ≤ 2 * A₁.card := by
    have h1 : (((A₂ ×ˢ A₂).filter bad).card : ℝ) =
        ∑ u ∈ A₂, ((A₂.filter fun u' => bad (u, u')).card : ℝ) := by
      rw [Finset.card_filter, Finset.sum_product]
      push_cast
      exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_boole]; congr!
    have h2 : ((A₂.filter fun u => ¬ ((A₂.filter fun u' => bad (u, u')).card : ℝ) ≤
        A₂.card / (16 * K)).card : ℝ) * (A₂.card / (16 * K)) ≤ ε * (A₂.card : ℝ) ^ 2 := by
      refine le_trans ?_ hbadpairs'
      rw [h1, ← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ _ _ fun u hu =>
        (not_le.1 (Finset.mem_filter.1 hu).2).le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Nat.cast_nonneg _
    have h3 : (A₁.card : ℝ) + ((A₂.filter fun u => ¬ ((A₂.filter fun u' => bad (u, u')).card : ℝ) ≤
        A₂.card / (16 * K)).card : ℝ) = A₂.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A₂) _
    set x : ℝ := ((A₂.filter fun u => ¬ ((A₂.filter fun u' => bad (u, u')).card : ℝ) ≤
        A₂.card / (16 * K)).card : ℝ)
    have h4 : (A₂.card / (32 * K) : ℝ) * (2 * x) ≤ A₂.card / (32 * K) * A₂.card := by
      calc (A₂.card / (32 * K) : ℝ) * (2 * x) = x * (A₂.card / (16 * K)) := by field_simp; ring
        _ ≤ _ := h2
        _ = _ := by rw [hε]; ring
    have h5 := le_of_mul_le_mul_left h4 (by positivity)
    linarith
  have hB₁size : (B.card : ℝ) ≤ 8 * K * B₁.card := by
    have h1 : (A₂.card : ℝ) * (B.card / (4 * K)) ≤
        ∑ v ∈ B, ((A₂.filter fun u => u * v ∈ C).card : ℝ) := by
      have e : ∑ v ∈ B, ((A₂.filter fun u => u * v ∈ C).card : ℝ) =
          ∑ u ∈ A₂, ((B.filter fun v => u * v ∈ C).card : ℝ) := by
        simp_rw [← Finset.sum_boole]
        exact Finset.sum_comm
      rw [e, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun u hu => (Finset.mem_filter.1 (hA₂ hu)).2.le
    rw [← Finset.sum_filter_add_sum_filter_not B (fun v => (A₂.card : ℝ) / (8 * K) <
      ((A₂.filter fun u => u * v ∈ C).card : ℝ))] at h1
    have h2 : ∑ v ∈ B₁, ((A₂.filter fun u => u * v ∈ C).card : ℝ) ≤ B₁.card * A₂.card := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun v _ => by exact_mod_cast Finset.card_filter_le _ _
    have h3 : ∑ v ∈ B.filter (fun v => ¬ (A₂.card : ℝ) / (8 * K) <
        ((A₂.filter fun u => u * v ∈ C).card : ℝ)), ((A₂.filter fun u => u * v ∈ C).card : ℝ) ≤
        B.card * (A₂.card / (8 * K)) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun v hv =>
        not_lt.1 (Finset.mem_filter.1 hv).2).trans ?_
      rw [nsmul_eq_mul]
      gcongr
      exact Finset.filter_subset _ _
    have h4 : (A₂.card : ℝ) * (B.card / (4 * K)) =
        A₂.card * (B.card / (8 * K)) + B.card * (A₂.card / (8 * K)) := by field_simp; ring
    have h5 : (A₂.card : ℝ) * (B.card / (8 * K)) ≤ A₂.card * B₁.card := by linarith
    have h6 := le_of_mul_le_mul_left h5 hA₂0
    rw [div_le_iff₀ (by positivity)] at h6
    linarith
  refine ⟨A₁, (Finset.filter_subset _ _).trans (hA₂.trans (Finset.filter_subset _ _)), B₁,
    Finset.filter_subset _ _, by nlinarith, hB₁size, ?_⟩
  -- the product set
  have hprod : ((A₁ * B₁).card : ℝ) * (A₂.card / (16 * K)) ≤ C.card * D.card := by
    have h2 : ∑ c ∈ A₁ * B₁, ((C.filter fun x => c * x⁻¹ ∈ D).card : ℝ) ≤ C.card * D.card := by
      have e : ∑ c ∈ A₁ * B₁, ((C.filter fun x => c * x⁻¹ ∈ D).card : ℝ) =
          ∑ x ∈ C, (((A₁ * B₁).filter fun c => c * x⁻¹ ∈ D).card : ℝ) := by
        simp_rw [← Finset.sum_boole]
        exact Finset.sum_comm
      rw [e, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun x _ => Nat.cast_le.2 ?_
      exact Finset.card_le_card_of_injOn (fun c => c * x⁻¹)
        (fun c hc => (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2)
        fun c _ c' _ h => mul_right_cancel h
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ fun c hc => ?_).trans h2
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.1 hc
    obtain ⟨hu2, hubad⟩ := Finset.mem_filter.1 hu
    have hvd := (Finset.mem_filter.1 hv).2
    have h3 : ((A₂.filter fun u' => u' * v ∈ C ∧ ¬ bad (u, u')).card : ℝ) ≤
        ((C.filter fun x => u * v * x⁻¹ ∈ D).card : ℝ) := by
      refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun u' => u' * v) ?_
        fun _ _ _ _ h => mul_right_cancel h)
      intro u' hu'
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hu')
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h2, Finset.mem_image.2 ⟨(u, u'),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu2, h1⟩, h3⟩, ?_⟩⟩)
      simp [mul_assoc]
    have h4 : ((A₂.filter fun u' => u' * v ∈ C).card : ℝ) ≤
        ((A₂.filter fun u' => u' * v ∈ C ∧ ¬ bad (u, u')).card : ℝ) +
          ((A₂.filter fun u' => bad (u, u')).card : ℝ) := by
      rw [← Nat.cast_add]
      refine Nat.cast_le.2 (le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _))
      intro u' hu'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu'
      by_cases h : bad (u, u')
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2, h⟩)
    have h5 : (A₂.card : ℝ) / (8 * K) = A₂.card / (16 * K) + A₂.card / (16 * K) := by
      field_simp; ring
    linarith
  have h1 : (A₂.card : ℝ) * (A₁ * B₁).card ≤ A₂.card * (2 ^ 20 * K ^ 8 * s) := by
    calc (A₂.card : ℝ) * (A₁ * B₁).card
        = 16 * K * ((A₁ * B₁).card * (A₂.card / (16 * K))) := by field_simp
      _ ≤ 16 * K * (C.card * D.card) := by gcongr
      _ ≤ 16 * K * ((2 * K * s) * (4096 * K ^ 5 * (8 * K * A₂.card))) := by
          gcongr
          exact hDcard.trans (by gcongr)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h1 hA₂0

end BSG

end Explicit

end Cnmc
