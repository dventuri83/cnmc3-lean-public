/-
# Growing the output (replaces [Li17, Step 4] and GUV)

The output `W₀` of the merging tree is short. It is made long by alternating extraction from two
long sources that are close to uniform: `R♯` on the side `B` and `S♯` on the side `A`. Stage `j`:
`W¹_j = ER_j(R♯, W_j)`, `W_{j+1} = ES_j(S♯, W¹_j)`; the tampered values are computed in the same
way. With the block extractor (`Block.lean`) each half step can double the length.

`GInv`: the state between two half steps, with a conditioning `C` of any type: the chain
`A ↔ C ↔ B`, the seed `V` on the side `A` and close to uniform given `C`, its tampered copy fixed
by `C`, and the min-entropy left in the two sources.

`half`: one half step (one `round`: fix the tampered output, extract, fix the seed).
`half_out`: the last half step, after which all of the seed's side is fixed.
`grow_spec`: `J` stages and a last stage.
-/
import Pseudorandom.Li17.LookAhead

open Finset

namespace Prob

variable {Ω α β νa νb τ τ' : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype νa] [DecidableEq νa] [Fintype νb] [DecidableEq νb]
  [Fintype τ] [DecidableEq τ] [Fintype τ'] [DecidableEq τ']

/-- The state of the growth between two half steps. -/
def GInv (P : Ω → ℝ) (A : Ω → α) (B : Ω → β) (Xa Xa' : Ω → νa) (Xb Xb' : Ω → νb)
    (V V' : Ω → τ) (D ka kb : ℝ) : Prop :=
  ∃ (ζ : Type) (_ : Fintype ζ) (_ : DecidableEq ζ) (C : Ω → ζ), Markov P A C B ∧
    Side A C Xa ∧ Side A C Xa' ∧ Side B C Xb ∧ Side B C Xb' ∧ Side A C V ∧ Det C V' ∧
    dev P V C ≤ D ∧ CondMinEnt P Xa C ka ∧ CondMinEnt P Xb C kb

lemma GInv_mono {P : Ω → ℝ} {A : Ω → α} {B : Ω → β} {Xa Xa' : Ω → νa} {Xb Xb' : Ω → νb}
    {V V' V2 V2' : Ω → τ} {D ka kb D' ka' kb' : ℝ} (hV : V2 = V ∧ V2' = V')
    (h : GInv P A B Xa Xa' Xb Xb' V V' D ka kb) (hD : D ≤ D') (hka : ka' ≤ ka) (hkb : kb' ≤ kb)
    (hP : ∀ ω, 0 ≤ P ω) : GInv P A B Xa Xa' Xb Xb' V2 V2' D' ka' kb' := by
  obtain ⟨rfl, rfl⟩ := hV
  obtain ⟨ζ, i1, i2, C, hM, h1, h2, h3, h4, h5, h6, hd, hka', hkb'⟩ := h
  exact ⟨ζ, i1, i2, C, hM, h1, h2, h3, h4, h5, h6, hd.trans hD, condMinEnt_mono hka hP hka',
    condMinEnt_mono hkb hP hkb'⟩

/-- One half step: extract from `Xb` (side `B`) with the seed `V` (side `A`). -/
theorem half [Nonempty νa] [Nonempty νb] [Nonempty τ] [Nonempty τ'] {P : Ω → ℝ}
    (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β} {Xa Xa' : Ω → νa} {Xb Xb' : Ω → νb}
    {V V' : Ω → τ} {D ka kb : ℝ} (h : GInv P A B Xa Xa' Xb Xb' V V' D ka kb)
    {E : νb → τ → τ'} {k s e m mt : ℝ} (he : 0 ≤ e) (hE : IsSExt E k e)
    (hc : (Fintype.card τ' : ℝ) ≤ 2 ^ m) (hct : (Fintype.card τ : ℝ) ≤ 2 ^ mt)
    (hk : k + s ≤ kb - m) :
    GInv P B A Xb Xb' Xa Xa' (fun ω => E (Xb ω) (V ω)) (fun ω => E (Xb' ω) (V' ω))
      ((e + 2 ^ (-s)) * mass P + D) (kb - m) (ka - mt) := by
  obtain ⟨ζ, _, _, C, hM, hXa, hXa', hXb, hXb', hV, hV', hD, hka, hkb⟩ := h
  have hM' := markov_symm hM
  have hF : Side B C (fun ω => E (Xb' ω) (V' ω)) := Side.app2 E hXb' (hV'.side B)
  have hH : CondMinEnt P Xb (fun ω => (C ω, E (Xb' ω) (V' ω))) (k + s) :=
    condMinEnt_mono hk hP (condMinEnt_pair hP _ hc hkb)
  have key := round hP hM' hXb hV hF hV he hE hD hH
  set C' : Ω → (ζ × τ') × τ := fun ω => ((C ω, E (Xb' ω) (V' ω)), V ω) with hC'
  have dC : Det C' C := ⟨fun p => p.1.1, fun _ => rfl⟩
  have dV : Det C' V := ⟨fun p => p.2, fun _ => rfl⟩
  have dF : Det C' (fun ω => E (Xb' ω) (V' ω)) := ⟨fun p => p.1.2, fun _ => rfl⟩
  refine ⟨(ζ × τ') × τ, inferInstance, inferInstance, C', markov_step hP hM' hF hV,
    hXb.refine dC, hXb'.refine dC, hXa.refine dC, hXa'.refine dC,
    Side.app2 E (hXb.refine dC) (dV.side B), dF, key, ?_, ?_⟩
  · exact cme_step_same hP hM' hXb hF hV hc hkb
  · exact cme_step_other hP hM' hXa hF hct hka

/-- The last half step: all of the seed's side is fixed afterwards. -/
theorem half_out [Nonempty νa] [Nonempty νb] [Nonempty τ] [Nonempty τ'] {P : Ω → ℝ}
    (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β} {Xa Xa' : Ω → νa} {Xb Xb' : Ω → νb}
    {V V' : Ω → τ} {D ka kb : ℝ} (h : GInv P A B Xa Xa' Xb Xb' V V' D ka kb)
    {E : νb → τ → τ'} {k s e m : ℝ} (he : 0 ≤ e) (hE : IsSExt E k e)
    (hc : (Fintype.card τ' : ℝ) ≤ 2 ^ m) (hk : k + s ≤ kb - m) :
    dev P (fun ω => E (Xb ω) (V ω)) (fun ω => (E (Xb' ω) (V' ω), A ω)) ≤
      (e + 2 ^ (-s)) * mass P + D := by
  obtain ⟨ζ, _, _, C, hM, -, -, hXb, hXb', hV, hV', hD, -, hkb⟩ := h
  have hM' := markov_symm hM
  have hF : Side B C (fun ω => E (Xb' ω) (V' ω)) := Side.app2 E hXb' (hV'.side B)
  have hH : CondMinEnt P Xb (fun ω => (C ω, E (Xb' ω) (V' ω))) (k + s) :=
    condMinEnt_mono hk hP (condMinEnt_pair hP _ hc hkb)
  have key := round hP hM' hXb hV hF (side_self A C id) he hE hD hH
  exact le_trans (dev_le_of_ae (fun p : (ζ × τ') × α => (p.1.2, p.2)) fun _ _ => rfl) key

section Grow

variable {Ω νR νS : Type} (τA τB : ℕ → Type)

/-- The grown seeds: `W_0` given, `W_{j+1} = ES_j(S♯, ER_j(R♯, W_j))`. -/
def grow (ER : ∀ j, νR → τA j → τB j) (ES : ∀ j, νS → τB j → τA (j + 1)) (W0 : Ω → τA 0)
    (Rs : Ω → νR) (Ss : Ω → νS) : (j : ℕ) → Ω → τA j
  | 0 => W0
  | j + 1 => fun ω => ES j (Ss ω) (ER j (Rs ω) (grow ER ES W0 Rs Ss j ω))

end Grow

variable {νR νS : Type} [Fintype νR] [DecidableEq νR] [Fintype νS] [DecidableEq νS]
  (τA τB : ℕ → Type) [∀ j, Fintype (τA j)] [∀ j, DecidableEq (τA j)] [∀ j, Nonempty (τA j)]
  [∀ j, Fintype (τB j)] [∀ j, DecidableEq (τB j)] [∀ j, Nonempty (τB j)]

/-- **The growth**: `J` stages, then a last stage whose second half fixes all of `B`. -/
theorem grow_spec [Nonempty νR] [Nonempty νS] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α}
    {B : Ω → β} {Ss Ss' : Ω → νS} {Rs Rs' : Ω → νR}
    {ER : ∀ j, νR → τA j → τB j} {ES : ∀ j, νS → τB j → τA (j + 1)} {W0 W0' : Ω → τA 0}
    {D0 kS0 kR0 e s : ℝ} (he : 0 ≤ e) {kRx kSx mA mB : ℕ → ℝ}
    (hER : ∀ j, IsSExt (ER j) (kRx j) e) (hES : ∀ j, IsSExt (ES j) (kSx j) e)
    (hcA : ∀ j, (Fintype.card (τA j) : ℝ) ≤ 2 ^ mA j)
    (hcB : ∀ j, (Fintype.card (τB j) : ℝ) ≤ 2 ^ mB j) (J : ℕ)
    (hkR : ∀ j ≤ J, kRx j + s ≤ kR0 - ∑ i ∈ range j, 2 * mB i - mB j)
    (hkS : ∀ j ≤ J, kSx j + s ≤ kS0 - ∑ i ∈ range j, (mA i + mA (i + 1)) - mA j - mA (j + 1))
    (h0 : GInv P A B Ss Ss' Rs Rs' W0 W0' D0 kS0 kR0) :
    dev P (grow τA τB ER ES W0 Rs Ss (J + 1))
      (fun ω => (grow τA τB ER ES W0' Rs' Ss' (J + 1) ω, B ω)) ≤
      (2 * J + 2) * ((e + 2 ^ (-s)) * mass P) + D0 := by
  set c := (e + 2 ^ (-s)) * mass P with hc
  -- the invariant before stage `j`
  have inv : ∀ j ≤ J, GInv P A B Ss Ss' Rs Rs' (grow τA τB ER ES W0 Rs Ss j)
      (grow τA τB ER ES W0' Rs' Ss' j) (2 * j * c + D0)
      (kS0 - ∑ i ∈ range j, (mA i + mA (i + 1))) (kR0 - ∑ i ∈ range j, 2 * mB i) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, range_zero, sum_empty, sub_zero]
      exact h0
    | succ j ih =>
      intro hj
      have h1 := half hP (ih (by omega)) (s := s) he (hER j) (hcB j) (hcA j) (hkR j (by omega))
      have h2 := half hP h1 (s := s) he (hES j) (hcA (j + 1)) (hcB j) (by
        have := hkS j (by omega); linarith)
      refine GInv_mono ⟨rfl, rfl⟩ h2 ?_ ?_ ?_ hP
      · push_cast; linarith
      · rw [sum_range_succ]; linarith
      · rw [sum_range_succ]; linarith
  have h1 := half hP (inv J le_rfl) (s := s) he (hER J) (hcB J) (hcA J) (hkR J le_rfl)
  have key := half_out hP h1 (s := s) he (hES J) (hcA (J + 1)) (by have := hkS J le_rfl; linarith)
  refine le_trans key ?_
  linarith

end Prob
