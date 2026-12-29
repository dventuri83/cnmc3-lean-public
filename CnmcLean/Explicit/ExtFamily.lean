/-
# The seed length of a strong extractor (Lemma C.25), and truncated outputs
-/
import CnmcLean.Explicit.ExtCount

open Finset

namespace Cnmc

namespace Explicit

/-- Lemma C.25: a strong seeded extractor with nontrivial output has error at least
`1/(2·|seeds|)`. -/
lemma seed_lb {B R O' : Type*} [Fintype B] [DecidableEq B] [Fintype R] [Nonempty R] [Fintype O']
    [DecidableEq O'] {E : B → R → O'} {k ε : ℝ} (hE : IsSeededExt E k ε) (f : O' → Bool)
    (hf : ∀ b, (univ.filter fun o => f o = b).card * 2 = Fintype.card O')
    (hk : (2 : ℝ) ^ k * 2 ≤ Fintype.card B) : 1 / (2 * Fintype.card R) ≤ ε := by
  classical
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  obtain ⟨r0⟩ := (inferInstance : Nonempty R)
  set S : Bool → Finset B := fun b => univ.filter fun x => f (E x r0) = b
  have hS : (S true).card + (S false).card = Fintype.card B := by
    simp only [S]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; cases f (E x r0) <;> simp
    · rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
  have hS' : (Fintype.card B : ℝ) = (S true).card + (S false).card := by exact_mod_cast hS.symm
  obtain ⟨b, hb⟩ : ∃ b, (Fintype.card B : ℝ) ≤ 2 * (S b).card := by
    by_cases h : (S false).card ≤ (S true).card
    · refine ⟨true, ?_⟩
      have : ((S false).card : ℝ) ≤ (S true).card := by exact_mod_cast h
      linarith
    · refine ⟨false, ?_⟩
      have : ((S true).card : ℝ) ≤ (S false).card := by push Not at h; exact_mod_cast h.le
      linarith
  have hkS : (2 : ℝ) ^ k ≤ (S b).card := by linarith
  have hne : (S b).Nonempty := by
    rw [← Finset.card_pos]; have : (0 : ℝ) < (S b).card := lt_of_lt_of_le (by positivity) hkS
    exact_mod_cast this
  have h := hE (unifOn (S b) hne) (unifOn_minEntropy hne hkS)
  set X := unifOn (S b) hne
  have hXs : ∀ x, X.prob x ≠ 0 → f (E x r0) = b := by
    intro x hx
    simp only [X, unifOn] at hx
    split_ifs at hx with hm
    · exact (Finset.mem_filter.1 hm).2
    · exact absurd rfl hx
  set T : R → O' → ℝ := fun r o =>
    (∑ x, if E x r = o then X.prob x * (1 / (Fintype.card R : ℝ)) else 0) -
      1 / (Fintype.card O' : ℝ) * (1 / (Fintype.card R : ℝ))
  have hO : (0 : ℝ) < Fintype.card O' := by
    have := hf b
    have : 0 < Fintype.card O' := by
      rcases Nat.eq_zero_or_pos (Fintype.card O') with h0 | h0
      · exfalso; rw [Fintype.card_eq_zero_iff] at h0
        obtain ⟨x, _⟩ := hne; exact h0.false (E x r0)
      · exact h0
    exact_mod_cast this
  have hsum : ∑ o, (if f o = b then T r0 o else 0) = 1 / (2 * Fintype.card R) := by
    rw [← Finset.sum_filter]
    simp only [T, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ o ∈ univ.filter (fun o => f o = b),
        ∑ x, (if E x r0 = o then X.prob x * (1 / (Fintype.card R : ℝ)) else 0) =
        1 / (Fintype.card R : ℝ) := by
      rw [Finset.sum_comm]
      have : ∀ x, ∑ o ∈ univ.filter (fun o => f o = b),
          (if E x r0 = o then X.prob x * (1 / (Fintype.card R : ℝ)) else 0) =
          X.prob x * (1 / (Fintype.card R : ℝ)) := by
        intro x
        rw [Finset.sum_ite_eq]
        split_ifs with hm
        · rfl
        · by_cases hx : X.prob x = 0
          · simp [hx]
          · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (E x r0), hXs x hx⟩) hm
      rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_mul, X.sum_one, one_mul]
    rw [h1]
    have h2 : ((univ.filter fun o => f o = b).card : ℝ) = Fintype.card O' / 2 := by
      rw [eq_div_iff two_ne_zero]; exact_mod_cast hf b
    rw [h2]
    field_simp
    ring
  -- the deviations at the seed `r0` add up to `0`, so the two events contribute the same amount
  have hzero : ∑ o, T r0 o = 0 := by
    simp only [T, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, X.sum_one]
    field_simp; ring
  have hlow : 1 / (Fintype.card R : ℝ) ≤ ∑ r, ∑ o, |T r o| := by
    calc 1 / (Fintype.card R : ℝ) = 2 * (∑ o, if f o = b then T r0 o else 0) - ∑ o, T r0 o := by
          rw [hsum, hzero]; field_simp; ring
      _ = ∑ o, (2 * (if f o = b then T r0 o else 0) - T r0 o) := by
          rw [Finset.sum_sub_distrib (f := fun o => 2 * (if f o = b then T r0 o else 0))
            (g := fun o => T r0 o), ← Finset.mul_sum]
      _ ≤ ∑ o, |T r0 o| := Finset.sum_le_sum fun o _ => by
          have h1 := le_abs_self (T r0 o)
          have h2 := neg_abs_le (T r0 o)
          split_ifs <;> linarith
      _ ≤ _ := Finset.single_le_sum (f := fun r => ∑ o, |T r o|)
          (fun r _ => Finset.sum_nonneg fun o _ => abs_nonneg _) (Finset.mem_univ r0)
  have : 1 / (2 * (Fintype.card R : ℝ)) = 1 / 2 * (1 / Fintype.card R) := by
    field_simp
  rw [this]
  exact le_trans (mul_le_mul_of_nonneg_left hlow (by norm_num)) h

/-- `IExt_ℓ` (Definition C.27): the first `l` bits of the output. -/
def truncE {B R : Type*} {ℓ : ℕ} (E : B → R → Bits ℓ) (l : ℕ) (b : B) (r : R) : Bits l :=
  prefixBits (E b r)

lemma card_prefix_fiber {ℓ l : ℕ} (hl : l ≤ ℓ) (z : Bits l) :
    (univ.filter fun w : Bits ℓ => (prefixBits w : Bits l) = z).card * 2 ^ l = 2 ^ ℓ := by
  have hs : ℓ = l + (ℓ - l) := by omega
  rw [← card_trunc_fiber hs z]
  congr 2
  ext w
  rw [Finset.mem_filter, Finset.mem_filter, prefixBits_eq hs w]

/-- If `E(·, r)` has fibres of equal size, then so has `E_l(·, r)`. This is the count for (C3) in
the proof of Theorem C.28(ii): `2^{ℓ_max - ℓ}` strings begin with `w`, and each of them has
`2^{n₄ - ℓ_max}` pre-images. -/
lemma truncE_fiber {B R : Type*} [Fintype B] {ℓ l : ℕ} (hl : l ≤ ℓ) {E : B → R → Bits ℓ}
    (hE : ∀ r o, (univ.filter fun b => E b r = o).card * 2 ^ ℓ = Fintype.card B) (r : R)
    (w : Bits l) : (univ.filter fun b => truncE E l b r = w).card * 2 ^ l = Fintype.card B := by
  have h1 : (univ.filter fun b => truncE E l b r = w).card =
      ∑ o ∈ univ.filter (fun o : Bits ℓ => (prefixBits o : Bits l) = w),
        (univ.filter fun b => E b r = o).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b => E b r)
      (t := univ.filter (fun o : Bits ℓ => (prefixBits o : Bits l) = w))]
    · refine Finset.sum_congr rfl fun o ho => ?_
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      unfold truncE; rw [h]; exact (Finset.mem_filter.1 ho).2
    · intro b hb
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2⟩)
  have key : (univ.filter fun b => truncE E l b r = w).card * 2 ^ l * 2 ^ ℓ =
      Fintype.card B * 2 ^ ℓ := by
    rw [h1, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun o _ => by rw [mul_right_comm, hE r o]]
    rw [Finset.sum_const, smul_eq_mul, ← card_prefix_fiber hl w]
    ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) key

end Explicit

end Cnmc
