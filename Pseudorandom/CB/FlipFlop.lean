/-
# The flip-flop with `t` tampered copies [Chattopadhyay16, Lemma 3.2.1]

The flip-flop of [Chattopadhyay16, Algorithm 1] (due to Cohen) is two halves of the same shape:
`hff(x, y, q, c) = Ext_y(y, r_c)`, where `(r_0, r_1)` are the two outputs of the look-ahead
extractor played between `x` and `q` (`r_0 = Ext_w(x, Slice(q))`,
`r_1 = Ext_w'(x, Ext_q(q, r_0))`), and `flip-flop(x, y, q, b) = hff(x, y, hff(x, y, q, b), ¬b)`.

Difference from the thesis: the thesis uses one extractor `Ext_w` for both rounds and one `Ext_y`
for both values of `c`. Our extractor (the (L2) hash) outputs at most half of its seed, so
`Ext_q(q, r_0)` is shorter than `Slice(q)`; we use two extractors `Ext_w, Ext_w'` (and
`Ext_y, Ext_y'`) with different seed lengths. The proof is the same.

We prove one lemma per half (`hff_false`, `hff_true`), with our own invariant `FFInv` (the
thesis' invariant is not stated precisely). The copies are indexed by `Fin t`; `A` collects the
variables of the `x`-side (`X` and its copies), `B` those of the `y`-side, and `A ↔ C ↔ B`, where
`C` is what has been fixed so far. The invariant says: `Q` is a function of `(B, C)` that is close
to uniform given `C`; every copy `Q^i` is a function of `(B, C)`; the copies in `I` ("already
broken") are fixed by `C`; `X` and `Y` keep enough min-entropy given `C`.

A half with `c = true` adds to `I` the copies with `c_i = false`; a half with `c = false` keeps
`I`. Hence a flip-flop with bit `b` adds every copy with `b_i ≠ b`.
-/
import Pseudorandom.CB.Round

open Finset

namespace Prob

section Card

variable {γ γ' : Type*} [Fintype γ] [Fintype γ']

lemma card_prod_le {x y : ℝ} (h1 : (Fintype.card γ : ℝ) ≤ 2 ^ x)
    (h2 : (Fintype.card γ' : ℝ) ≤ 2 ^ y) : (Fintype.card (γ × γ') : ℝ) ≤ 2 ^ (x + y) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num)]
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)

lemma card_pi_le (t : ℕ) {x : ℝ} (h : (Fintype.card γ : ℝ) ≤ 2 ^ x) :
    (Fintype.card (Fin t → γ) : ℝ) ≤ 2 ^ (t * x) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h t

lemma card_unit_le : (Fintype.card Unit : ℝ) ≤ 2 ^ (0 : ℝ) := by simp

end Card

variable {Ω α β νX νY νQ νQ' σ ρ σ1 ρ1 : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype νX] [DecidableEq νX] [Fintype νY] [DecidableEq νY] [Fintype νQ]
  [DecidableEq νQ] [Fintype νQ'] [DecidableEq νQ'] [Fintype σ] [DecidableEq σ] [Fintype ρ]
  [DecidableEq ρ] [Fintype σ1] [DecidableEq σ1] [Fintype ρ1] [DecidableEq ρ1]

section Defs

variable (Ew : νX → σ → ρ) (Eq : νQ → ρ → σ1) (Ew1 : νX → σ1 → ρ1) (Ey : νY → ρ → νQ')
  (Ey1 : νY → ρ1 → νQ') (sl : νQ → σ)

/-- First output of the look-ahead extractor: `r_0 = Ext_w(x, Slice(q))`. -/
def la0 (x : νX) (q : νQ) : ρ := Ew x (sl q)

/-- Second output of the look-ahead extractor: `r_1 = Ext_w'(x, Ext_q(q, r_0))`. -/
def la1 (x : νX) (q : νQ) : ρ1 := Ew1 x (Eq q (Ew x (sl q)))

/-- Half of the flip-flop: `Ext_y(y, r_c)`. -/
def hff (x : νX) (y : νY) (q : νQ) (c : Bool) : νQ' :=
  if c then Ey1 y (la1 Ew Eq Ew1 sl x q) else Ey y (la0 Ew sl x q)

end Defs

/-- The invariant of the flip-flop chain (see the module docstring). -/
def FFInv {t : ℕ} {ζ0 : Type} (P : Ω → ℝ) (A : Ω → α) (B : Ω → β) (Z0 : Ω → ζ0) (X : Ω → νX)
    (Y : Ω → νY) (Q : Ω → νQ) (Qi : Fin t → Ω → νQ) (I : Finset (Fin t)) (D kx ky : ℝ) : Prop :=
  ∃ (ζ : Type) (_ : Fintype ζ) (_ : DecidableEq ζ) (C : Ω → ζ), Markov P A C B ∧ Det C Z0 ∧
    Side B C Q ∧ (∀ i, Side B C (Qi i)) ∧ (∀ i ∈ I, Det C (Qi i)) ∧ dev P Q C ≤ D ∧
    CondMinEnt P X C kx ∧ CondMinEnt P Y C ky

variable {t : ℕ} {ζ0 : Type} [Nonempty σ] [Nonempty ρ] [Nonempty σ1] [Nonempty ρ1] [Nonempty νQ]
  [Nonempty νQ'] [Nonempty νX] [Nonempty νY]

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Half flip-flop with `c = false`**: two rounds (`r_0`, then `Ext_y(Y, r_0)`), no new broken
copy. -/
theorem hff_false {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β} {Z0 : Ω → ζ0}
    (xA : α → νX) (xAi : Fin t → α → νX) (yB : β → νY) (yBi : Fin t → β → νY)
    {Q : Ω → νQ} {Qi : Fin t → Ω → νQ} {I : Finset (Fin t)} {D kx ky : ℝ}
    {Ew : νX → σ → ρ} (Eq : νQ → ρ → σ1) (Ew1 : νX → σ1 → ρ1) {Ey : νY → ρ → νQ'}
    (Ey1 : νY → ρ1 → νQ') {sl : νQ → σ} (ci : Fin t → Bool)
    {kw kyE ε s0 mr nq nq' : ℝ} (hε : 0 ≤ ε) (hEw : IsSExt Ew kw ε) (hEy : IsSExt Ey kyE ε)
    (hsl : ∀ r', ((univ.filter fun q => sl q = r').card : ℝ) * Fintype.card σ = Fintype.card νQ)
    (hρ : (Fintype.card ρ : ℝ) ≤ 2 ^ mr) (hρ1 : (Fintype.card ρ1 : ℝ) ≤ 2 ^ mr)
    (hQc : (Fintype.card νQ : ℝ) ≤ 2 ^ nq)
    (hQc' : (Fintype.card νQ' : ℝ) ≤ 2 ^ nq')
    (hkx : kw + s0 ≤ kx - t * (mr + mr)) (hky : kyE + s0 ≤ ky - (1 + t) * nq - t * nq')
    (h : FFInv P A B Z0 (fun ω => xA (A ω)) (fun ω => yB (B ω)) Q Qi I D kx ky) :
    FFInv P A B Z0 (fun ω => xA (A ω)) (fun ω => yB (B ω))
      (fun ω => hff Ew Eq Ew1 Ey Ey1 sl (xA (A ω)) (yB (B ω)) (Q ω) false)
      (fun i ω => hff Ew Eq Ew1 Ey Ey1 sl (xAi i (A ω)) (yBi i (B ω)) (Qi i ω) (ci i)) I
      ((ε + 2 ^ (-s0)) * mass P + ((ε + 2 ^ (-s0)) * mass P + D))
      (kx - t * (mr + mr) - (mr + t * (mr + mr))) (ky - (nq + t * nq) - t * nq') := by
  -- no `classical`: it would clash with the decidability instances of the statement
  obtain ⟨ζ, _, _, C, hM, hZ, hQ, hQi, hI, hD, hX, hY⟩ := h
  -- the variables of the two rounds
  set ri0 : Fin t → Ω → ρ := fun i ω => Ew (xAi i (A ω)) (sl (Qi i ω)) with hri0
  set ri1 : Fin t → Ω → ρ1 := fun i ω => Ew1 (xAi i (A ω)) (Eq (Qi i ω) (ri0 i ω)) with hri1
  set F1 : Ω → Fin t → ρ × ρ1 := fun ω i =>
    if i ∈ I then (ri0 i ω, ri1 i ω) else Classical.arbitrary _ with hF1
  set G1 : Ω → νQ × (Fin t → νQ) := fun ω => (Q ω, fun i => Qi i ω) with hG1
  set C1 := fun ω => ((C ω, F1 ω), G1 ω) with hC1
  set r0 : Ω → ρ := fun ω => Ew (xA (A ω)) (sl (Q ω)) with hr0
  set qi : Fin t → Ω → νQ' := fun i ω =>
    if ci i then Ey1 (yBi i (B ω)) (ri1 i ω) else Ey (yBi i (B ω)) (ri0 i ω) with hqi
  set F2 : Ω → Fin t → νQ' := fun ω i => if i ∈ I then qi i ω else Classical.arbitrary _ with hF2
  set G2 : Ω → ρ × (Fin t → ρ × ρ1) := fun ω => (r0 ω, fun i => (ri0 i ω, ri1 i ω)) with hG2
  -- round 1: `r_0 = Ext_w(X, Slice(Q))`
  have hri0I : ∀ i ∈ I, Side A C (ri0 i) := fun i hi =>
    Side.app2 Ew (side_self A C (xAi i)) (((hI i hi).map sl).side A)
  have hri1I : ∀ i ∈ I, Side A C (ri1 i) := fun i hi =>
    Side.app2 Ew1 (side_self A C (xAi i)) (Side.app2 Eq ((hI i hi).side A) (hri0I i hi))
  have hF1 : Side A C F1 := Side.pi_ite (fun i ω => (ri0 i ω, ri1 i ω)) (· ∈ I) _
    fun i hi => Side.app2 Prod.mk (hri0I i hi) (hri1I i hi)
  have hG1 : Side B C G1 := Side.app2 Prod.mk hQ (Side.pi hQi)
  have hM1 : Markov P A C1 B := markov_step hP hM hF1 hG1
  have hH1 : CondMinEnt P (fun ω => xA (A ω)) (fun ω => (C ω, F1 ω)) (kw + s0) :=
    condMinEnt_mono hkx hP (condMinEnt_pair hP F1 (card_pi_le t (card_prod_le hρ hρ1)) hX)
  have hR1 : dev P r0 C1 ≤ (ε + 2 ^ (-s0)) * mass P + D :=
    round hP hM (side_self A C xA) (hQ.map sl) hF1 hG1 hε hEw
      ((dev_out_le P Q C sl hsl).trans hD) hH1
  -- what is fixed after round 1
  have hQd1 : Det C1 Q := det_step_G.map Prod.fst
  have hQid1 : ∀ i, Det C1 (Qi i) := fun i => det_step_G.map (fun g : νQ × (Fin t → νQ) => g.2 i)
  have hri0d1 : ∀ i ∈ I, Det C1 (ri0 i) := fun i hi =>
    ⟨fun c => (c.1.2 i).1, fun ω => by
      show _ = (if i ∈ I then (ri0 i ω, ri1 i ω) else Classical.arbitrary _).1; rw [if_pos hi]⟩
  have hri1d1 : ∀ i ∈ I, Det C1 (ri1 i) := fun i hi =>
    ⟨fun c => (c.1.2 i).2, fun ω => by
      show _ = (if i ∈ I then (ri0 i ω, ri1 i ω) else Classical.arbitrary _).2; rw [if_pos hi]⟩
  have hr0s : Side A C1 r0 := Side.app2 Ew (side_self A C1 xA) ((hQd1.map sl).side A)
  have hri0s : ∀ i, Side A C1 (ri0 i) := fun i =>
    Side.app2 Ew (side_self A C1 (xAi i)) (((hQid1 i).map sl).side A)
  have hri1s : ∀ i, Side A C1 (ri1 i) := fun i =>
    Side.app2 Ew1 (side_self A C1 (xAi i)) (Side.app2 Eq ((hQid1 i).side A) (hri0s i))
  -- round 2: `Q' = Ext_y(Y, r_0)`, fixing the copies of `I` first
  have hqiI : ∀ i ∈ I, Side B C1 (qi i) := fun i hi =>
    Side.app2 (fun y (p : ρ1 × ρ) => if ci i then Ey1 y p.1 else Ey y p.2)
      (side_self B C1 (yBi i)) ((Det.app2 Prod.mk (hri1d1 i hi) (hri0d1 i hi)).side B)
  have hF2 : Side B C1 F2 := Side.pi_ite qi (· ∈ I) _ hqiI
  have hG2 : Side A C1 G2 :=
    Side.app2 Prod.mk hr0s (Side.pi fun i => Side.app2 Prod.mk (hri0s i) (hri1s i))
  set C2 := fun ω => ((C1 ω, F2 ω), G2 ω) with hC2
  have hM2 : Markov P A C2 B := markov_symm (markov_step hP (markov_symm hM1) hF2 hG2)
  have hY1 : CondMinEnt P (fun ω => yB (B ω)) C1 (ky - (nq + t * nq)) :=
    cme_step_other hP hM (side_self B C yB) hF1 (card_prod_le hQc (card_pi_le t hQc)) hY
  have hH2 : CondMinEnt P (fun ω => yB (B ω)) (fun ω => (C1 ω, F2 ω)) (kyE + s0) :=
    condMinEnt_mono (by linarith) hP (condMinEnt_pair hP F2 (card_pi_le t hQc') hY1)
  have hR2 : dev P (fun ω => Ey (yB (B ω)) (r0 ω)) C2 ≤
      (ε + 2 ^ (-s0)) * mass P + ((ε + 2 ^ (-s0)) * mass P + D) :=
    round hP (markov_symm hM1) (side_self B C1 yB) hr0s hF2 hG2 hε hEy hR1 hH2
  -- the new invariant
  have hr0d2 : Det C2 r0 := det_step_G.map Prod.fst
  have hri0d2 : ∀ i, Det C2 (ri0 i) := fun i =>
    det_step_G.map (fun g : ρ × (Fin t → ρ × ρ1) => (g.2 i).1)
  have hri1d2 : ∀ i, Det C2 (ri1 i) := fun i =>
    det_step_G.map (fun g : ρ × (Fin t → ρ × ρ1) => (g.2 i).2)
  have hC21 : Det C2 C1 := det_step_C
  refine ⟨_, inferInstance, inferInstance, C2, hM2, Det.refine hC21 (Det.refine det_step_C hZ),
    Side.app2 Ey (side_self B C2 yB) (hr0d2.side B), fun i => ?_, fun i hi => ?_, hR2, ?_, ?_⟩
  · exact Side.app2 (fun y (p : ρ1 × ρ) => if ci i then Ey1 y p.1 else Ey y p.2)
      (side_self B C2 (yBi i)) ((Det.app2 Prod.mk (hri1d2 i) (hri0d2 i)).side B)
  · refine ⟨fun c => c.1.2 i, fun ω => ?_⟩
    show _ = (if i ∈ I then qi i ω else Classical.arbitrary _)
    rw [if_pos hi]; rfl
  · have h1 : CondMinEnt P (fun ω => xA (A ω)) C1 (kx - t * (mr + mr)) :=
      cme_step_same hP hM (side_self A C xA) hF1 hG1 (card_pi_le t (card_prod_le hρ hρ1)) hX
    exact cme_step_other hP (markov_symm hM1) (side_self A C1 xA) hF2
      (card_prod_le hρ (card_pi_le t (card_prod_le hρ hρ1))) h1
  · exact cme_step_same hP (markov_symm hM1) (side_self B C1 yB) hF2 hG2 (card_pi_le t hQc') hY1

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
/-- **Half flip-flop with `c = true`**: four rounds (`r_0`, `s_1 = Ext_q(Q, r_0)`,
`r_1 = Ext_w(X, s_1)`, `Ext_y(Y, r_1)`), on smaller weights on which `Q` has min-entropy
(`exists_cap`); the copies with `c_i = false` become fixed. -/
theorem hff_true {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β} {Z0 : Ω → ζ0}
    (xA : α → νX) (xAi : Fin t → α → νX) (yB : β → νY) (yBi : Fin t → β → νY)
    {Q : Ω → νQ} {Qi : Fin t → Ω → νQ} {I : Finset (Fin t)} {D kx ky : ℝ}
    {Ew : νX → σ → ρ} {Eq : νQ → ρ → σ1} {Ew1 : νX → σ1 → ρ1} {Ey : νY → ρ → νQ'}
    {Ey1 : νY → ρ1 → νQ'} {sl : νQ → σ} (ci : Fin t → Bool)
    {kw kq kyE ε s0 mr ms nq nq' : ℝ} (hε : 0 ≤ ε) (hEw : IsSExt Ew kw ε)
    (hEq : IsSExt Eq kq ε) (hEw1 : IsSExt Ew1 kw ε) (hEy1 : IsSExt Ey1 kyE ε)
    (hsl : ∀ r', ((univ.filter fun q => sl q = r').card : ℝ) * Fintype.card σ = Fintype.card νQ)
    (hρ : (Fintype.card ρ : ℝ) ≤ 2 ^ mr) (hσ : (Fintype.card σ : ℝ) ≤ 2 ^ ms)
    (hρ1 : (Fintype.card ρ1 : ℝ) ≤ 2 ^ mr) (hσ1 : (Fintype.card σ1 : ℝ) ≤ 2 ^ ms)
    (hQc : (Fintype.card νQ : ℝ) = 2 ^ nq) (hQc' : (Fintype.card νQ' : ℝ) ≤ 2 ^ nq')
    (hmr : 0 ≤ mr) (hD2 : 2 * D ≤ mass P)
    (hkx : kw + s0 ≤ kx - (mr + 2 * t * mr) - 1) (hkq : kq + s0 ≤ nq - 2 - (ms + t * ms))
    (hky : kyE + s0 ≤ ky - 2 * (ms + t * ms) - t * nq' - 1)
    (h : FFInv P A B Z0 (fun ω => xA (A ω)) (fun ω => yB (B ω)) Q Qi I D kx ky) :
    FFInv P A B Z0 (fun ω => xA (A ω)) (fun ω => yB (B ω))
      (fun ω => hff Ew Eq Ew1 Ey Ey1 sl (xA (A ω)) (yB (B ω)) (Q ω) true)
      (fun i ω => hff Ew Eq Ew1 Ey Ey1 sl (xAi i (A ω)) (yBi i (B ω)) (Qi i ω) (ci i))
      (I ∪ univ.filter fun i => ci i = false)
      (4 * ((ε + 2 ^ (-s0)) * mass P) + 3 * D)
      (kx - (2 * mr + 3 * t * mr)) (ky - (2 * (ms + t * ms) + t * nq')) := by
  obtain ⟨ζ, _, _, C, hM, hZ, hQ, hQi, hI, hD, hX, hY⟩ := h
  obtain ⟨gQ, hgQ⟩ := hQ
  -- the smaller weights
  obtain ⟨w, hw, hloss, hMw, hQent⟩ := exists_cap hP hM gQ hgQ hD hD2
  set P' : Ω → ℝ := fun ω => P ω * w (B ω) (C ω) with hP'
  have h0' : ∀ ω, 0 ≤ P' ω := fun ω => mul_nonneg (hP ω) (hw _ _).1
  have h1' : ∀ ω, P' ω ≤ P ω := fun ω => mul_le_of_le_one_right (hP ω) (hw _ _).2
  have hmass : mass P ≤ 2 * mass P' := by linarith
  have hmass' : mass P' ≤ mass P := sum_le_sum fun ω _ => h1' ω
  have hQ : Side B C Q := ⟨gQ, hgQ⟩
  rw [hQc, Real.logb_rpow (by norm_num) (by norm_num)] at hQent
  -- the variables of the four rounds
  set ri0 : Fin t → Ω → ρ := fun i ω => Ew (xAi i (A ω)) (sl (Qi i ω)) with hri0
  set si1 : Fin t → Ω → σ1 := fun i ω => Eq (Qi i ω) (ri0 i ω) with hsi1
  set ri1 : Fin t → Ω → ρ1 := fun i ω => Ew1 (xAi i (A ω)) (si1 i ω) with hri1
  set F1 : Ω → Fin t → ρ1 := fun ω i => if i ∈ I then ri1 i ω else Classical.arbitrary _ with hF1
  set G1 : Ω → σ × (Fin t → σ) := fun ω => (sl (Q ω), fun i => sl (Qi i ω)) with hG1
  set C1 := fun ω => ((C ω, F1 ω), G1 ω) with hC1
  set r0 : Ω → ρ := fun ω => Ew (xA (A ω)) (sl (Q ω)) with hr0
  set F2 : Ω → Unit := fun _ => () with hF2
  set G2 : Ω → ρ × (Fin t → ρ) := fun ω => (r0 ω, fun i => ri0 i ω) with hG2
  set C2 := fun ω => ((C1 ω, F2 ω), G2 ω) with hC2
  set s1 : Ω → σ1 := fun ω => Eq (Q ω) (r0 ω) with hs1
  set F3 : Ω → Unit := fun _ => () with hF3
  set G3 : Ω → σ1 × (Fin t → σ1) := fun ω => (s1 ω, fun i => si1 i ω) with hG3
  set C3 := fun ω => ((C2 ω, F3 ω), G3 ω) with hC3
  set r1 : Ω → ρ1 := fun ω => Ew1 (xA (A ω)) (s1 ω) with hr1
  set qi : Fin t → Ω → νQ' := fun i ω =>
    if ci i then Ey1 (yBi i (B ω)) (ri1 i ω) else Ey (yBi i (B ω)) (ri0 i ω) with hqi
  set F4 : Ω → Fin t → νQ' := fun ω i =>
    if i ∈ I ∨ ci i = false then qi i ω else Classical.arbitrary _ with hF4
  set G4 : Ω → ρ1 × (Fin t → ρ1) := fun ω => (r1 ω, fun i => ri1 i ω) with hG4
  set C4 := fun ω => ((C3 ω, F4 ω), G4 ω) with hC4
  have hC1C : Det C1 C := det_step_C
  have hC2C1 : Det C2 C1 := det_step_C
  have hC3C2 : Det C3 C2 := det_step_C
  have hC4C3 : Det C4 C3 := det_step_C
  have hC2C : Det C2 C := Det.refine hC2C1 hC1C
  have hC3C : Det C3 C := Det.refine hC3C2 hC2C
  have hC3C1 : Det C3 C1 := Det.refine hC3C2 hC2C1
  have hC4C2 : Det C4 C2 := Det.refine hC4C3 hC3C2
  -- round 1: `r_0 = Ext_w(X, Slice(Q))`
  have hri1I : ∀ i ∈ I, Side A C (ri1 i) := fun i hi =>
    Side.app2 Ew1 (side_self A C (xAi i)) (Side.app2 Eq ((hI i hi).side A)
      (Side.app2 Ew (side_self A C (xAi i)) (((hI i hi).map sl).side A)))
  have hF1s : Side A C F1 := Side.pi_ite ri1 (· ∈ I) _ hri1I
  have hG1s : Side B C G1 := Side.app2 Prod.mk (hQ.map sl) (Side.pi fun i => (hQi i).map sl)
  have hM1 : Markov P A C1 B := markov_step hP hM hF1s hG1s
  have hM1' : Markov P' A C1 B := markov_step h0' hMw hF1s hG1s
  have hX1 : CondMinEnt P (fun ω => xA (A ω)) C1 (kx - t * mr) :=
    cme_step_same hP hM (side_self A C xA) hF1s hG1s (card_pi_le t hρ1) hX
  have hR1 : dev P' r0 C1 ≤ (ε + 2 ^ (-s0)) * mass P' + (D + D) := by
    refine round h0' hMw (side_self A C xA) (hQ.map sl) hF1s hG1s hε hEw ?_ ?_
    · refine (dev_out_le P' Q C sl hsl).trans ((dev_le_weights h1' Q C).trans ?_)
      linarith
    · refine condMinEnt_mono ?_ h0' (condMinEnt_le_weights h0' h1' hmass
        (condMinEnt_pair hP F1 (card_pi_le t hρ1) hX))
      nlinarith
  have hri1d1 : ∀ i ∈ I, Det C1 (ri1 i) := fun i hi =>
    ⟨fun c => c.1.2 i, fun ω => by
      show _ = (if i ∈ I then ri1 i ω else Classical.arbitrary _); rw [if_pos hi]⟩
  have hsd1 : Det C1 (fun ω => sl (Q ω)) := det_step_G.map Prod.fst
  have hsid1 : ∀ i, Det C1 (fun ω => sl (Qi i ω)) := fun i =>
    det_step_G.map (fun g : σ × (Fin t → σ) => g.2 i)
  have hr0s : Side A C1 r0 := Side.app2 Ew (side_self A C1 xA) (hsd1.side A)
  have hri0s : ∀ i, Side A C1 (ri0 i) := fun i =>
    Side.app2 Ew (side_self A C1 (xAi i)) ((hsid1 i).side A)
  -- round 2: `s_1 = Ext_q(Q, r_0)`
  have hF2s : Side B C1 F2 := (det_const C1 ()).side B
  have hG2s : Side A C1 G2 := Side.app2 Prod.mk hr0s (Side.pi hri0s)
  have hM2 : Markov P A C2 B := markov_symm (markov_step hP (markov_symm hM1) hF2s hG2s)
  have hM2' : Markov P' A C2 B := markov_symm (markov_step h0' (markov_symm hM1') hF2s hG2s)
  have hR2 : dev P' s1 C2 ≤
      (ε + 2 ^ (-s0)) * mass P' + ((ε + 2 ^ (-s0)) * mass P' + (D + D)) := by
    refine round h0' (markov_symm hM1') (hQ.refine hC1C) hr0s hF2s hG2s hε hEq hR1 ?_
    refine condMinEnt_mono ?_ h0' (condMinEnt_pair h0' F2 card_unit_le
      (cme_step_other h0' hMw hQ hF1s (card_prod_le hσ (card_pi_le t hσ)) hQent))
    linarith
  have hr0d2 : Det C2 r0 := det_step_G.map Prod.fst
  have hri0d2 : ∀ i, Det C2 (ri0 i) := fun i => det_step_G.map (fun g : ρ × (Fin t → ρ) => g.2 i)
  have hs1s : Side B C2 s1 := Side.app2 Eq (hQ.refine hC2C) (hr0d2.side B)
  have hsi1s : ∀ i, Side B C2 (si1 i) := fun i =>
    Side.app2 Eq ((hQi i).refine hC2C) ((hri0d2 i).side B)
  have hX2 : CondMinEnt P (fun ω => xA (A ω)) C2 (kx - t * mr - (mr + t * mr)) :=
    cme_step_other hP (markov_symm hM1) (side_self A C1 xA) hF2s
      (card_prod_le hρ (card_pi_le t hρ)) hX1
  have hY1 : CondMinEnt P (fun ω => yB (B ω)) C1 (ky - (ms + t * ms)) :=
    cme_step_other hP hM (side_self B C yB) hF1s (card_prod_le hσ (card_pi_le t hσ)) hY
  have hY2 : CondMinEnt P (fun ω => yB (B ω)) C2 (ky - (ms + t * ms) - 0) :=
    cme_step_same hP (markov_symm hM1) (side_self B C1 yB) hF2s hG2s card_unit_le hY1
  -- round 3: `r_1 = Ext_w(X, s_1)`
  have hF3s : Side A C2 F3 := (det_const C2 ()).side A
  have hG3s : Side B C2 G3 := Side.app2 Prod.mk hs1s (Side.pi hsi1s)
  have hM3 : Markov P A C3 B := markov_step hP hM2 hF3s hG3s
  have hM3' : Markov P' A C3 B := markov_step h0' hM2' hF3s hG3s
  have hR3 : dev P' r1 C3 ≤ (ε + 2 ^ (-s0)) * mass P' +
      ((ε + 2 ^ (-s0)) * mass P' + ((ε + 2 ^ (-s0)) * mass P' + (D + D))) := by
    refine round h0' hM2' (side_self A C2 xA) hs1s hF3s hG3s hε hEw1 hR2 ?_
    refine condMinEnt_mono ?_ h0' (condMinEnt_le_weights h0' h1' hmass
      (condMinEnt_pair hP F3 card_unit_le hX2))
    nlinarith
  have hs1d3 : Det C3 s1 := det_step_G.map Prod.fst
  have hsi1d3 : ∀ i, Det C3 (si1 i) := fun i =>
    det_step_G.map (fun g : σ1 × (Fin t → σ1) => g.2 i)
  have hr1s : Side A C3 r1 := Side.app2 Ew1 (side_self A C3 xA) (hs1d3.side A)
  have hri1s : ∀ i, Side A C3 (ri1 i) := fun i =>
    Side.app2 Ew1 (side_self A C3 (xAi i)) ((hsi1d3 i).side A)
  have hX3 : CondMinEnt P (fun ω => xA (A ω)) C3 (kx - t * mr - (mr + t * mr) - 0) :=
    cme_step_same hP hM2 (side_self A C2 xA) hF3s hG3s card_unit_le hX2
  have hY3 : CondMinEnt P (fun ω => yB (B ω)) C3 (ky - (ms + t * ms) - 0 - (ms + t * ms)) :=
    cme_step_other hP hM2 (side_self B C2 yB) hF3s (card_prod_le hσ1 (card_pi_le t hσ1)) hY2
  -- round 4: `Q' = Ext_y(Y, r_1)`, fixing first the copies of `I` and those with `c_i = false`
  have hqis : ∀ i, (i ∈ I ∨ ci i = false) → Side B C3 (qi i) := by
    intro i hi
    rcases hi with hi | hi
    · exact Side.app2 (fun y (p : ρ1 × ρ) => if ci i then Ey1 y p.1 else Ey y p.2)
        (side_self B C3 (yBi i)) ((Det.app2 Prod.mk (Det.refine hC3C1 (hri1d1 i hi))
          (Det.refine hC3C2 (hri0d2 i))).side B)
    · show Side B C3 (fun ω =>
        if ci i then Ey1 (yBi i (B ω)) (ri1 i ω) else Ey (yBi i (B ω)) (ri0 i ω))
      simp only [hi, Bool.false_eq_true, if_false]
      exact Side.app2 Ey (side_self B C3 (yBi i)) ((Det.refine hC3C2 (hri0d2 i)).side B)
  have hF4s : Side B C3 F4 := Side.pi_ite qi (fun i => i ∈ I ∨ ci i = false) _ hqis
  have hG4s : Side A C3 G4 := Side.app2 Prod.mk hr1s (Side.pi hri1s)
  have hM4 : Markov P A C4 B := markov_symm (markov_step hP (markov_symm hM3) hF4s hG4s)
  have hR4 : dev P' (fun ω => Ey1 (yB (B ω)) (r1 ω)) C4 ≤ (ε + 2 ^ (-s0)) * mass P' +
      ((ε + 2 ^ (-s0)) * mass P' + ((ε + 2 ^ (-s0)) * mass P' +
        ((ε + 2 ^ (-s0)) * mass P' + (D + D)))) := by
    refine round h0' (markov_symm hM3') (side_self B C3 yB) hr1s hF4s hG4s hε hEy1 hR3 ?_
    refine condMinEnt_mono ?_ h0' (condMinEnt_le_weights h0' h1' hmass
      (condMinEnt_pair hP F4 (card_pi_le t hQc') hY3))
    linarith
  -- the new invariant
  have hr1d4 : Det C4 r1 := det_step_G.map Prod.fst
  have hri1d4 : ∀ i, Det C4 (ri1 i) := fun i => det_step_G.map (fun g : ρ1 × (Fin t → ρ1) => g.2 i)
  have he : 0 ≤ ε + 2 ^ (-s0) := by positivity
  have hem : (ε + 2 ^ (-s0)) * mass P' ≤ (ε + 2 ^ (-s0)) * mass P :=
    mul_le_mul_of_nonneg_left hmass' he
  refine ⟨_, inferInstance, inferInstance, C4, hM4, Det.refine hC4C3 (Det.refine hC3C hZ),
    Side.app2 Ey1 (side_self B C4 yB) (hr1d4.side B), fun i => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · exact Side.app2 (fun y (p : ρ1 × ρ) => if ci i then Ey1 y p.1 else Ey y p.2)
      (side_self B C4 (yBi i)) ((Det.app2 Prod.mk (hri1d4 i) (Det.refine hC4C2 (hri0d2 i))).side B)
  · have hi' : i ∈ I ∨ ci i = false := by simpa using hi
    refine ⟨fun c => c.1.2 i, fun ω => ?_⟩
    show _ = (if i ∈ I ∨ ci i = false then qi i ω else Classical.arbitrary _)
    rw [if_pos hi']; rfl
  · have := dev_le_weights' h1' (fun ω => Ey1 (yB (B ω)) (r1 ω)) C4
    exact this.trans (by linarith)
  · exact condMinEnt_mono (by nlinarith) hP (cme_step_other hP (markov_symm hM3)
      (side_self A C3 xA) hF4s (card_prod_le hρ1 (card_pi_le t hρ1)) hX3)
  · exact condMinEnt_mono (by linarith) hP
      (cme_step_same hP (markov_symm hM3) (side_self B C3 yB) hF4s hG4s (card_pi_le t hQc') hY3)

end Prob
