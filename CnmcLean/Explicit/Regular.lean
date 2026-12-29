/-
# Regular codes satisfy the criterion up to (LC) (Appendix C.1: Lemma C.1)
-/
import CnmcLean.Skeleton.Criterion

open Finset

namespace Cnmc

namespace Explicit

open Decoder

variable {t : ℕ} {Q M : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]

/-- Condition (RH) of Lemma C.1: every heavy box `X ⊆ K` satisfies
`| |Γ_μ ∩ X| − p|X|/|ℳ| | ≤ δ_reg p|X|/|ℳ|` for every message `μ`. -/
def RegularHeavy (C : Decoder t Q M) (K : Fin t → Finset Q) (vh p δ : ℝ) : Prop :=
  ∀ X : Fin t → Finset Q, (∀ i, X i ⊆ K i) → vh ≤ ((box X).card : ℝ) → ∀ m : M,
    |(C.labCount (box X) m : ℝ) - p * (box X).card / Fintype.card M| ≤
      δ * (p * (box X).card / Fintype.card M)

section

variable (C : Decoder t Q M) {K : Fin t → Finset Q} {vh p δ : ℝ}

lemma sum_lab (X : Finset (Word t Q)) :
    ∑ m, (C.labCount X m : ℝ) = (C.valid ∩ X).card := by
  rw [← C.sum_labCount (Finset.inter_subset_left (s₁ := C.valid) (s₂ := X))]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold Decoder.labCount
  congr 2
  ext c
  simp only [Finset.mem_filter, Finset.mem_inter, C.mem_valid]
  exact ⟨fun h => ⟨⟨⟨m, h.2⟩, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- (RH) summed over the messages. -/
lemma sum_regular [Nonempty M] (hRH : RegularHeavy C K vh p δ) {X : Fin t → Finset Q}
    (hX : ∀ i, X i ⊆ K i) (hh : vh ≤ ((box X).card : ℝ)) :
    ∑ m, |(C.labCount (box X) m : ℝ) - p * (box X).card / Fintype.card M| ≤
      δ * (p * (box X).card) := by
  have hK : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine (Finset.sum_le_sum fun m _ => hRH X hX hh m).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The first display in the proof of Lemma C.1:
`(1 − δ_reg) p|X| ≤ |Γ ∩ X| ≤ (1 + δ_reg) p|X|` for every heavy box `X ⊆ K`. The upper bound is
(UH) with `δ_U = δ_reg`. -/
lemma valid_box_bounds [Nonempty M] (hRH : RegularHeavy C K vh p δ) {X : Fin t → Finset Q}
    (hX : ∀ i, X i ⊆ K i) (hh : vh ≤ ((box X).card : ℝ)) :
    (1 - δ) * p * (box X).card ≤ (C.valid ∩ box X).card ∧
      ((C.valid ∩ box X).card : ℝ) ≤ (1 + δ) * p * (box X).card := by
  have hK : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have h' := (Finset.abs_sum_le_sum_abs _ _).trans (sum_regular C hRH hX hh)
  rw [Finset.sum_sub_distrib, sum_lab, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hK.ne'] at h'
  have := abs_le.1 h'
  constructor <;> linarith

/-- Lemma C.1, (BAL): a heavy box `X ⊆ K` satisfies `imb(Γ ∩ X) ≤ δ_reg p|X|`. -/
lemma regular_bal [Nonempty M] (hRH : RegularHeavy C K vh p δ) {X : Fin t → Finset Q}
    (hX : ∀ i, X i ⊆ K i) (hh : vh ≤ ((box X).card : ℝ)) :
    C.imb (C.valid ∩ box X) ≤ δ * p * (box X).card := by
  have hK : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  obtain ⟨h2, h3⟩ := valid_box_bounds C hRH hX hh
  set g : ℝ := p * (box X).card with hg
  set N : ℝ := ((C.valid ∩ box X).card : ℝ) with hN
  have h4 : |g - N| ≤ δ * g := by
    rw [abs_le]; constructor <;> simp only [hg] <;> linarith
  have e : ∀ m, C.labCount (C.valid ∩ box X) m = C.labCount (box X) m := by
    intro m
    unfold Decoder.labCount
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_inter, C.mem_valid]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨m, h.2⟩, h.1⟩, h.2⟩⟩
  -- the bound for one message `μ`
  have h5 : ∀ m : M, |(C.labCount (C.valid ∩ box X) m : ℝ) - N / Fintype.card M| ≤
      2 * δ * g / Fintype.card M := by
    intro m
    calc _ ≤ |(C.labCount (box X) m : ℝ) - g / Fintype.card M| + |g - N| / Fintype.card M := by
          rw [e, show (C.labCount (box X) m : ℝ) - N / Fintype.card M =
            ((C.labCount (box X) m : ℝ) - g / Fintype.card M) + (g - N) / Fintype.card M by ring,
            ← abs_of_pos hK, ← abs_div, abs_of_pos hK]
          exact abs_add_le _ _
      _ ≤ δ * (g / Fintype.card M) + δ * g / Fintype.card M := by
          have := hRH X hX hh m
          gcongr
      _ = _ := by ring
  -- we sum over `μ` and we divide by `2`
  unfold Decoder.imb
  rw [← hN]
  calc _ ≤ 1 / 2 * ∑ _m : M, 2 * δ * g / Fintype.card M := by gcongr with m; exact h5 m
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hg]; field_simp

/-- Lemma C.1, (E): if (RL) holds, i.e. every light box `X ⊆ K` contains less than `τ|Γ|` codewords,
then a box `B ⊆ K` with `|Γ ∩ B| ≥ τ|Γ|` is heavy, and (E) holds with `δ_E = δ_reg`. -/
lemma regular_e [Nonempty M] (hRH : RegularHeavy C K vh p δ) {τ : ℝ}
    (hRL : ∀ X : Fin t → Finset Q, (∀ i, X i ⊆ K i) → ((box X).card : ℝ) < vh →
      ((C.valid ∩ box X).card : ℝ) < τ * C.valid.card)
    {B : Fin t → Finset Q} (hB : ∀ i, B i ⊆ K i)
    (hm : τ * C.valid.card ≤ (C.valid ∩ box B).card) :
    (1 - δ) * p * (box B).card ≤ (C.valid ∩ box B).card := by
  have hh : vh ≤ ((box B).card : ℝ) := by
    by_contra hl
    exact absurd hm (not_le.2 (hRL B hB (not_le.1 hl)))
  exact (valid_box_bounds C hRH hB hh).1

end

end Explicit

end Cnmc
