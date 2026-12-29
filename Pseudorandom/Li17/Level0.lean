/-
# Level 0 of the merging tree ([Li17, Claim 5.4], variant)

Row `i` of level `0` is the flip-flop correlation breaker of `CB/Concrete.lean` with one advice
bit (the bit `i` of the advice) and one tampered copy: `V⁰_i = acbBits 1 1 u m nX nY (s₀, r₀, α_i)`.
`level0_spec`: if the bits differ, the row is close to uniform given its tampered copy, `C₀` and
`(r₀, r'₀)`. The source `s₀` (side `A`) is only close to uniform: it is capped first
(`exists_cap`). Both inputs are functions of a side and of `C₀`, so the flip-flop is applied with
the sides `(A, C₀)` and `(B, C₀)` (`markov_with_cond`).
-/
import Pseudorandom.Li17.Growth
import Pseudorandom.CB.Concrete

open Finset

namespace Prob

variable {Ω α β ζ : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype ζ] [DecidableEq ζ]

/-- The advice of one bit. -/
def bit1 (b : Bool) : Fin 1 → Bool := fun _ => b

set_option maxHeartbeats 1000000 in
/-- **Level 0**: one advice bit, one tampered copy with the other bit. -/
theorem level0_spec (u m nX nY : ℕ) {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β}
    {C0 : Ω → ζ} (hM : Markov P A C0 B) {S S' : Ω → (Fin nX → Bool)} (hS : Side A C0 S)
    (hS' : Side A C0 S') {R R' : Ω → (Fin nY → Bool)} (hR : Side B C0 R) (hR' : Side B C0 R')
    {b b' : Bool} (hb : b ≠ b') {δS δ : ℝ} (hSd : dev P S C0 ≤ δS) (hRd : dev P R C0 ≤ δ)
    (h2 : 2 * δS ≤ mass P)
    (hlogX : Real.logb 2 nX ≤ u) (hlogY : Real.logb 2 nY ≤ u)
    (hX0n : nqL 1 1 u m 0 ≤ nX) (hY0n : nqL 1 1 u m 0 ≤ nY)
    (hkx0 : 2 + ∑ i ∈ range (2 * 1), (2 + 4 * (1 : ℕ)) * (2 * ((bB 1 1 u m i : ℝ) + 1)) + 6 * u +
      (1 + (1 : ℕ)) * m ≤ nX - 2)
    (hny : 3 + 2 * ∑ i ∈ range (2 * 1), ((1 + (1 : ℕ)) * (nqL 1 1 u m i : ℝ) +
      2 * (2 * ((bA 1 1 u m i : ℝ) + 1) + (1 : ℕ) * (2 * ((bA 1 1 u m i : ℝ) + 1))) +
      (1 : ℕ) * (nqL 1 1 u m (i + 1) : ℝ)) + 3 * u ≤ nY)
    (hsmall : 4 * 9 ^ 1 * ((δ + δS) + 2 * (2 : ℝ) ^ (-(u : ℝ)) * mass P) + (δ + δS) ≤
      mass P - δS) :
    dev P (fun ω => acbBits 1 1 u m nX nY (S ω) (R ω) (bit1 b))
      (fun ω => ((C0 ω, (R ω, R' ω)), acbBits 1 1 u m nX nY (S' ω) (R' ω) (bit1 b'))) ≤
      9 ^ 1 * (4 * (2 : ℝ) ^ (-(u : ℝ)) * mass P + 3 * (δ + δS)) + δS := by
  obtain ⟨gS, hgS⟩ := hS
  obtain ⟨gS', hgS'⟩ := hS'
  obtain ⟨gR, hgR⟩ := hR
  obtain ⟨gR', hgR'⟩ := hR'
  set A' : Ω → α × ζ := fun ω => (A ω, C0 ω) with hA'
  set B' : Ω → β × ζ := fun ω => (B ω, C0 ω) with hB'
  have hM1 : Markov P A' C0 B' := markov_with_cond hM
  -- cap `S`
  obtain ⟨w, hw, hloss, hMw, hent⟩ := exists_cap hP (markov_symm hM1)
    (fun (a : α × ζ) (_ : ζ) => gS a.1 a.2) (fun ω => hgS ω) hSd h2
  set P' : Ω → ℝ := fun ω => P ω * w (A' ω) (C0 ω) with hP'
  have h0' : ∀ ω, 0 ≤ P' ω := fun ω => mul_nonneg (hP ω) (hw _ _).1
  have h1' : ∀ ω, P' ω ≤ P ω := fun ω => mul_le_of_le_one_right (hP ω) (hw _ _).2
  have hM' : Markov P' A' C0 B' := markov_symm hMw
  have hlog : Real.logb 2 (Fintype.card ((Fin nX → Bool))) = nX := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog] at hent
  have hRd' : dev P' R C0 ≤ δ + δS := by
    have := dev_le_weights h1' R C0; linarith
  have hX : CondMinEnt P' (fun ω => (fun a : α × ζ => gS a.1 a.2) (A' ω)) C0 (nX - 2) := by
    have e : (fun ω => (fun a : α × ζ => gS a.1 a.2) (A' ω)) = S := funext fun ω => (hgS ω).symm
    rw [e]; exact hent
  have hY : dev P' (fun ω => (fun p : β × ζ => gR p.1 p.2) (B' ω)) C0 ≤ δ + δS := by
    have e : (fun ω => (fun p : β × ζ => gR p.1 p.2) (B' ω)) = R := funext fun ω => (hgR ω).symm
    rw [e]; exact hRd'
  have hmass' : mass P - mass P' ≤ δS := hloss
  have hsm' : 4 * 9 ^ 1 * ((δ + δS) + 2 * (2 : ℝ) ^ (-(u : ℝ)) * mass P') + (δ + δS) ≤
      mass P' := by
    have hm : mass P' ≤ mass P := sum_le_sum fun ω _ => h1' ω
    have : (0 : ℝ) ≤ 2 ^ (-(u : ℝ)) := by positivity
    nlinarith
  have key := acbBits_spec (t := 1) 1 u m nX nY h0' hM' (fun a : α × ζ => gS a.1 a.2)
    (fun _ (a : α × ζ) => gS' a.1 a.2) (fun p : β × ζ => gR p.1 p.2)
    (fun _ (p : β × ζ) => gR' p.1 p.2) (bit1 b) (fun _ => bit1 b')
    (fun _ h => hb (congrFun h 0).symm) hlogX hlogY hX0n hY0n hX hY hkx0 hny hsm'
  have back := dev_le_weights' h1' (fun ω => acbBits 1 1 u m nX nY (S ω) (R ω) (bit1 b))
    (fun ω => ((C0 ω, (R ω, R' ω)), acbBits 1 1 u m nX nY (S' ω) (R' ω) (bit1 b')))
  have a1 : dev P' (fun ω => acbBits 1 1 u m nX nY (S ω) (R ω) (bit1 b))
      (fun ω => ((C0 ω, (R ω, R' ω)), acbBits 1 1 u m nX nY (S' ω) (R' ω) (bit1 b'))) ≤
      9 ^ 1 * (4 * (2 : ℝ) ^ (-(u : ℝ)) * mass P' + 3 * (δ + δS)) := by
    have e : (fun ω => acbBits 1 1 u m nX nY (S ω) (R ω) (bit1 b)) = fun ω => acbBits 1 1 u m nX nY
        ((fun a : α × ζ => gS a.1 a.2) (A' ω)) ((fun p : β × ζ => gR p.1 p.2) (B' ω)) (bit1 b) :=
      funext fun ω => by simp only [hA', hB', ← hgS, ← hgR]
    rw [e]
    refine le_trans (dev_le_of_ae (fun p : ζ × (Fin 1 → (Fin m → Bool)) × (β × ζ) =>
      ((p.1, (gR p.2.2.1 p.2.2.2, gR' p.2.2.1 p.2.2.2)), p.2.1 0)) fun ω _ => ?_) key
    simp only [hA', hB', ← hgS', ← hgR, ← hgR']
  have hm : mass P' ≤ mass P := sum_le_sum fun ω _ => h1' ω
  have : (0 : ℝ) ≤ 2 ^ (-(u : ℝ)) := by positivity
  nlinarith

end Prob
