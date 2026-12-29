/-
# Correlation breaker with advice [Chattopadhyay16, Lemma 3.3.1]

The correlation breaker chains flip-flops, one per advice bit (thesis, Algorithm 2). A flip-flop
is two halves (`FlipFlop.lean`), so we chain `2ℓ` halves; the half number `j` has its own types
and extractors (the strings get shorter along the chain, since the hash we use outputs fewer bits
than its seed; with constant `ℓ` and `t` this costs a constant factor).

* `hff_step`: one half, both values of the bit, with uniform bounds.
* `chain_inv`: the invariant along the chain; the set of fixed copies after `j` halves is
  `brokenSet j`.
* `brokenSet_eq_univ`: with distinct advice, every copy is fixed after `2ℓ` halves (thesis,
  Claim 3.3.2).
* `final_out`: the last extraction `Ext(X, Slice(Q))`, close to uniform given the outputs of all
  copies and all the variables of the seed's side. This makes the correlation breaker strong in
  the sense of [Li23, Definition 3.4]; the thesis outputs `Q` itself.
-/
import Pseudorandom.CB.FlipFlop

open Finset

namespace Prob

variable {Ω α β νX νY : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] [Fintype νX] [DecidableEq νX] [Fintype νY] [DecidableEq νY]
  [Nonempty νX] [Nonempty νY] {t : ℕ} {ζ0 : Type}

lemma FFInv.D_nonneg {νQ : Type} [Fintype νQ] [DecidableEq νQ] {P : Ω → ℝ} {A : Ω → α}
    {B : Ω → β} {Z0 : Ω → ζ0} {X : Ω → νX} {Y : Ω → νY} {Q : Ω → νQ} {Qi : Fin t → Ω → νQ}
    {I : Finset (Fin t)} {D kx ky : ℝ} (h : FFInv P A B Z0 X Y Q Qi I D kx ky) : 0 ≤ D := by
  obtain ⟨_, _, _, C, -, -, -, -, -, hD, -, -⟩ := h
  exact (dev_nonneg _ _ _).trans hD

lemma FFInv.mono {νQ : Type} [Fintype νQ] [DecidableEq νQ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {A : Ω → α} {B : Ω → β} {Z0 : Ω → ζ0} {X : Ω → νX} {Y : Ω → νY} {Q : Ω → νQ}
    {Qi : Fin t → Ω → νQ} {I I' : Finset (Fin t)} {D D' kx kx' ky ky' : ℝ}
    (h : FFInv P A B Z0 X Y Q Qi I D kx ky) (hI : I' ⊆ I) (hD : D ≤ D') (hx : kx' ≤ kx)
    (hy : ky' ≤ ky) : FFInv P A B Z0 X Y Q Qi I' D' kx' ky' := by
  obtain ⟨ζ, _, _, C, hM, hZ, hQ, hQi, hIC, hDC, hX, hY⟩ := h
  exact ⟨ζ, inferInstance, inferInstance, C, hM, hZ, hQ, hQi, fun i hi => hIC i (hI hi),
    hDC.trans hD, condMinEnt_mono hx hP hX, condMinEnt_mono hy hP hY⟩

/-- One half of the flip-flop, for both values of the bit. -/
theorem hff_step {νQ νQ' σ ρ σ1 ρ1 : Type} [Fintype νQ] [DecidableEq νQ] [Fintype νQ']
    [DecidableEq νQ'] [Fintype σ] [DecidableEq σ] [Fintype ρ] [DecidableEq ρ] [Fintype σ1]
    [DecidableEq σ1] [Fintype ρ1] [DecidableEq ρ1] [Nonempty σ] [Nonempty ρ] [Nonempty σ1]
    [Nonempty ρ1] [Nonempty νQ] [Nonempty νQ'] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α}
    {B : Ω → β} {Z0 : Ω → ζ0}
    (xA : α → νX) (xAi : Fin t → α → νX) (yB : β → νY) (yBi : Fin t → β → νY)
    {Q : Ω → νQ} {Qi : Fin t → Ω → νQ} {I : Finset (Fin t)} {D kx ky : ℝ}
    {Ew : νX → σ → ρ} {Eq : νQ → ρ → σ1} {Ew1 : νX → σ1 → ρ1} {Ey : νY → ρ → νQ'}
    {Ey1 : νY → ρ1 → νQ'} {sl : νQ → σ} (c : Bool) (ci : Fin t → Bool)
    {kw kq kyE ε s0 mr ms nq nq' : ℝ} (hε : 0 ≤ ε) (hEw : IsSExt Ew kw ε)
    (hEq : IsSExt Eq kq ε) (hEw1 : IsSExt Ew1 kw ε) (hEy : IsSExt Ey kyE ε)
    (hEy1 : IsSExt Ey1 kyE ε)
    (hsl : ∀ r', ((univ.filter fun q => sl q = r').card : ℝ) * Fintype.card σ = Fintype.card νQ)
    (hρ : (Fintype.card ρ : ℝ) ≤ 2 ^ mr) (hσ : (Fintype.card σ : ℝ) ≤ 2 ^ ms)
    (hρ1 : (Fintype.card ρ1 : ℝ) ≤ 2 ^ mr) (hσ1 : (Fintype.card σ1 : ℝ) ≤ 2 ^ ms)
    (hQc : (Fintype.card νQ : ℝ) = 2 ^ nq) (hQc' : (Fintype.card νQ' : ℝ) ≤ 2 ^ nq')
    (hmr : 0 ≤ mr) (hms : 0 ≤ ms) (hnq : 0 ≤ nq) (hD2 : 2 * D ≤ mass P)
    (hkx : kw + s0 ≤ kx - (mr + 2 * t * mr) - 1) (hkq : kq + s0 ≤ nq - 2 - (ms + t * ms))
    (hky : kyE + s0 ≤ ky - ((1 + t) * nq + 2 * (ms + t * ms) + t * nq') - 1)
    (h : FFInv P A B Z0 (fun ω => xA (A ω)) (fun ω => yB (B ω)) Q Qi I D kx ky) :
    FFInv P A B Z0 (fun ω => xA (A ω)) (fun ω => yB (B ω))
      (fun ω => hff Ew Eq Ew1 Ey Ey1 sl (xA (A ω)) (yB (B ω)) (Q ω) c)
      (fun i ω => hff Ew Eq Ew1 Ey Ey1 sl (xAi i (A ω)) (yBi i (B ω)) (Qi i ω) (ci i))
      (if c then I ∪ univ.filter (fun i => ci i = false) else I)
      (4 * ((ε + 2 ^ (-s0)) * mass P) + 3 * D)
      (kx - (2 * mr + 4 * t * mr)) (ky - ((1 + t) * nq + 2 * (ms + t * ms) + t * nq')) := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have htmr : 0 ≤ t * mr := mul_nonneg ht hmr
  have htms : 0 ≤ t * ms := mul_nonneg ht hms
  have htnq : 0 ≤ t * nq := mul_nonneg ht hnq
  have hD0 := h.D_nonneg
  have he : 0 ≤ (ε + 2 ^ (-s0)) * mass P :=
    mul_nonneg (by positivity) (mass_nonneg hP)
  cases c
  · refine (hff_false hP xA xAi yB yBi Eq Ew1 Ey1 ci hε hEw hEy hsl hρ hρ1 hQc.le hQc' ?_ ?_
      h).mono hP
      (by simp) (by linarith) (by linarith) (by linarith)
    · linarith
    · linarith
  · refine (hff_true hP xA xAi yB yBi ci hε hEw hEq hEw1 hEy1 hsl hρ hσ hρ1 hσ1 hQc hQc' hmr
      hD2 hkx hkq ?_ h).mono hP (by simp) le_rfl (by linarith) (by linarith)
    linarith

section Chain

variable (Qt σt ρt σ1t ρ1t : ℕ → Type) [∀ j, Fintype (Qt j)] [∀ j, DecidableEq (Qt j)]
  [∀ j, Nonempty (Qt j)] [∀ j, Fintype (σt j)] [∀ j, DecidableEq (σt j)] [∀ j, Nonempty (σt j)]
  [∀ j, Fintype (ρt j)] [∀ j, DecidableEq (ρt j)] [∀ j, Nonempty (ρt j)]
  [∀ j, Fintype (σ1t j)] [∀ j, DecidableEq (σ1t j)] [∀ j, Nonempty (σ1t j)]
  [∀ j, Fintype (ρ1t j)] [∀ j, DecidableEq (ρ1t j)] [∀ j, Nonempty (ρ1t j)]
  (Ew : ∀ j, νX → σt j → ρt j) (Eq : ∀ j, Qt j → ρt j → σ1t j) (Ew1 : ∀ j, νX → σ1t j → ρ1t j)
  (Ey : ∀ j, νY → ρt j → Qt (j + 1)) (Ey1 : ∀ j, νY → ρ1t j → Qt (j + 1))
  (sl : ∀ j, Qt j → σt j)

/-- The chain of halves of flip-flops: `chain c x y q j` is the state after `j` halves, the half
number `j` using the bit `c j`. -/
def chain (c : ℕ → Bool) (x : νX) (y : νY) (q : Qt 0) : (j : ℕ) → Qt j
  | 0 => q
  | j + 1 => hff (Ew j) (Eq j) (Ew1 j) (Ey j) (Ey1 j) (sl j) x y (chain c x y q j) (c j)

/-- The copies that are fixed after `j` halves. -/
def brokenSet (c : ℕ → Bool) (ci : Fin t → ℕ → Bool) : ℕ → Finset (Fin t)
  | 0 => ∅
  | j + 1 => if c j then brokenSet c ci j ∪ univ.filter (fun i => ci i j = false)
      else brokenSet c ci j

variable {Qt σt ρt σ1t ρ1t}

/-- The invariant along the chain. The parameters of the half number `j` are `mr j` (seed of
`Ext_y`), `ms j`, `nq j` (`Q` has `2 ^ nq j` values) and the min-entropy thresholds of the three
extractors; `D`, `kx`, `ky` are the bounds after `j` halves. -/
theorem chain_inv {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β} {Z0 : Ω → ζ0}
    (xA : α → νX) (xAi : Fin t → α → νX) (yB : β → νY) (yBi : Fin t → β → νY)
    (Q0 : Ω → Qt 0) (Qi0 : Fin t → Ω → Qt 0) (c : ℕ → Bool) (ci : Fin t → ℕ → Bool)
    {kw kq kyE mr ms nq D kx ky : ℕ → ℝ} {ε s0 : ℝ} (hε : 0 ≤ ε)
    (J : ℕ)
    (hEw : ∀ j < J, IsSExt (Ew j) (kw j) ε) (hEq : ∀ j < J, IsSExt (Eq j) (kq j) ε)
    (hEw1 : ∀ j < J, IsSExt (Ew1 j) (kw j) ε) (hEy : ∀ j < J, IsSExt (Ey j) (kyE j) ε)
    (hEy1 : ∀ j < J, IsSExt (Ey1 j) (kyE j) ε)
    (hsl : ∀ j < J, ∀ r', ((univ.filter fun q => sl j q = r').card : ℝ) * Fintype.card (σt j) =
      Fintype.card (Qt j))
    (hρ : ∀ j < J, (Fintype.card (ρt j) : ℝ) ≤ 2 ^ mr j)
    (hσ : ∀ j < J, (Fintype.card (σt j) : ℝ) ≤ 2 ^ ms j)
    (hρ1 : ∀ j < J, (Fintype.card (ρ1t j) : ℝ) ≤ 2 ^ mr j)
    (hσ1 : ∀ j < J, (Fintype.card (σ1t j) : ℝ) ≤ 2 ^ ms j)
    (hQc : ∀ j ≤ J, (Fintype.card (Qt j) : ℝ) = 2 ^ nq j)
    (hmr : ∀ j < J, 0 ≤ mr j) (hms : ∀ j < J, 0 ≤ ms j) (hnq : ∀ j < J, 0 ≤ nq j)
    (hD2 : ∀ j < J, 2 * D j ≤ mass P)
    (hDs : ∀ j < J, 4 * ((ε + 2 ^ (-s0)) * mass P) + 3 * D j ≤ D (j + 1))
    (hkxs : ∀ j < J, kx (j + 1) ≤ kx j - (2 * mr j + 4 * t * mr j))
    (hkys : ∀ j < J, ky (j + 1) ≤
      ky j - ((1 + t) * nq j + 2 * (ms j + t * ms j) + t * nq (j + 1)))
    (hkx : ∀ j < J, kw j + s0 ≤ kx j - (mr j + 2 * t * mr j) - 1)
    (hkq : ∀ j < J, kq j + s0 ≤ nq j - 2 - (ms j + t * ms j))
    (hky : ∀ j < J, kyE j + s0 ≤
      ky j - ((1 + t) * nq j + 2 * (ms j + t * ms j) + t * nq (j + 1)) - 1)
    (h0 : FFInv P A B Z0 (fun ω => xA (A ω)) (fun ω => yB (B ω)) Q0 Qi0 ∅ (D 0) (kx 0) (ky 0)) :
    FFInv P A B Z0 (fun ω => xA (A ω)) (fun ω => yB (B ω))
      (fun ω => chain Qt σt ρt σ1t ρ1t Ew Eq Ew1 Ey Ey1 sl c (xA (A ω)) (yB (B ω)) (Q0 ω) J)
      (fun i ω => chain Qt σt ρt σ1t ρ1t Ew Eq Ew1 Ey Ey1 sl (ci i) (xAi i (A ω)) (yBi i (B ω)) (Qi0 i ω) J)
      (brokenSet c ci J) (D J) (kx J) (ky J) := by
  induction J with
  | zero => exact h0
  | succ J ih =>
    have ih' := ih (fun j hj => hEw j (by omega)) (fun j hj => hEq j (by omega))
      (fun j hj => hEw1 j (by omega)) (fun j hj => hEy j (by omega))
      (fun j hj => hEy1 j (by omega)) (fun j hj => hsl j (by omega))
      (fun j hj => hρ j (by omega)) (fun j hj => hσ j (by omega)) (fun j hj => hρ1 j (by omega))
      (fun j hj => hσ1 j (by omega)) (fun j hj => hQc j (by omega)) (fun j hj => hmr j (by omega))
      (fun j hj => hms j (by omega)) (fun j hj => hnq j (by omega))
      (fun j hj => hD2 j (by omega)) (fun j hj => hDs j (by omega))
      (fun j hj => hkxs j (by omega)) (fun j hj => hkys j (by omega))
      (fun j hj => hkx j (by omega)) (fun j hj => hkq j (by omega)) (fun j hj => hky j (by omega))
    have hJ : J < J + 1 := Nat.lt_succ_self J
    exact (hff_step hP xA xAi yB yBi (c J) (fun i => ci i J) hε (hEw J hJ) (hEq J hJ) (hEw1 J hJ)
      (hEy J hJ) (hEy1 J hJ) (hsl J hJ) (hρ J hJ) (hσ J hJ) (hρ1 J hJ) (hσ1 J hJ) (hQc J hJ.le)
      (hQc (J + 1) le_rfl).le (hmr J hJ) (hms J hJ) (hnq J hJ) (hD2 J hJ) (hkx J hJ)
      (hkq J hJ) (hky J hJ) ih').mono hP (by simp [brokenSet]) (hDs J hJ) (hkxs J hJ)
      (hkys J hJ)

end Chain

/-- The bits of the halves for an advice string `z` of length `ℓ`: the flip-flop number `h` uses
`z h` and then `¬ z h`. -/
def advBits {ℓ : ℕ} (z : Fin ℓ → Bool) (j : ℕ) : Bool :=
  if h : j / 2 < ℓ then (if j % 2 = 0 then z ⟨j / 2, h⟩ else !z ⟨j / 2, h⟩) else false

lemma brokenSet_mono (c : ℕ → Bool) (ci : Fin t → ℕ → Bool) {j j' : ℕ} (h : j ≤ j') :
    brokenSet c ci j ⊆ brokenSet c ci j' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    simp only [brokenSet]; split_ifs <;> simp

/-- [Chattopadhyay16, Claim 3.3.2]: with distinct advice every copy is fixed after `2ℓ` halves. -/
lemma brokenSet_eq_univ {ℓ : ℕ} (z : Fin ℓ → Bool) (zi : Fin t → Fin ℓ → Bool)
    (hz : ∀ i, zi i ≠ z) : brokenSet (advBits z) (fun i => advBits (zi i)) (2 * ℓ) = univ := by
  refine eq_univ_of_forall fun i => ?_
  obtain ⟨h, hh⟩ : ∃ h, zi i h ≠ z h := by
    by_contra hc; push_neg at hc; exact hz i (funext hc)
  have hl : h.1 < ℓ := h.2
  cases hzh : z h
  · -- the second half of flip-flop `h` has bit `true`, the copy `false`
    have hzi : zi i h = true := by
      rw [hzh] at hh; cases h' : zi i h <;> simp_all
    have hj : 2 * h.1 + 1 + 1 ≤ 2 * ℓ := by omega
    refine brokenSet_mono _ _ hj ?_
    have e1 : (2 * h.1 + 1) / 2 = h.1 := by omega
    have e2 : (2 * h.1 + 1) % 2 = 1 := by omega
    have hc : advBits z (2 * h.1 + 1) = true := by
      simp only [advBits, e1, e2, hl, dif_pos]; simp [hzh]
    have hci : advBits (zi i) (2 * h.1 + 1) = false := by
      simp only [advBits, e1, e2, hl, dif_pos]; simp [hzi]
    simp [brokenSet, hc, hci]
  · have hzi : zi i h = false := by
      rw [hzh] at hh; cases h' : zi i h <;> simp_all
    have hj : 2 * h.1 + 1 ≤ 2 * ℓ := by omega
    refine brokenSet_mono _ _ hj ?_
    have e1 : (2 * h.1) / 2 = h.1 := by omega
    have e2 : (2 * h.1) % 2 = 0 := by omega
    have hc : advBits z (2 * h.1) = true := by
      simp only [advBits, e1, e2, hl, dif_pos]; simp [hzh]
    have hci : advBits (zi i) (2 * h.1) = false := by
      simp only [advBits, e1, e2, hl, dif_pos]; simp [hzi]
    simp [brokenSet, hc, hci]

/-- **The last extraction.** Once every copy of `Q` is fixed, `Ext(X, Slice(Q))` is close to
uniform given `Z0`, the outputs of all copies and all the variables of the seed's side. -/
theorem final_out {νQ σ ρ : Type} [Fintype νQ] [DecidableEq νQ] [Fintype σ] [DecidableEq σ]
    [Fintype ρ] [DecidableEq ρ] [Nonempty σ] [Nonempty ρ] [Nonempty νQ] [Fintype ζ0] [DecidableEq ζ0]
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β} {Z0 : Ω → ζ0}
    (xA : α → νX) (xAi : Fin t → α → νX) {Y : Ω → νY} {Q : Ω → νQ} {Qi : Fin t → Ω → νQ}
    {D kx ky : ℝ} {E : νX → σ → ρ} {sl : νQ → σ} {k ε s0 m : ℝ} (hε : 0 ≤ ε)
    (hE : IsSExt E k ε)
    (hsl : ∀ r', ((univ.filter fun q => sl q = r').card : ℝ) * Fintype.card σ = Fintype.card νQ)
    (hρ : (Fintype.card ρ : ℝ) ≤ 2 ^ m) (hkx : k + s0 ≤ kx - t * m)
    (h : FFInv P A B Z0 (fun ω => xA (A ω)) Y Q Qi univ D kx ky) :
    dev P (fun ω => E (xA (A ω)) (sl (Q ω)))
      (fun ω => (Z0 ω, (fun i => E (xAi i (A ω)) (sl (Qi i ω))), B ω)) ≤
      (ε + 2 ^ (-s0)) * mass P + D := by
  obtain ⟨ζ, _, _, C, hM, hZ, hQ, -, hI, hD, hX, -⟩ := h
  have hF : Side A C (fun ω i => E (xAi i (A ω)) (sl (Qi i ω))) :=
    Side.pi fun i => Side.app2 E (side_self A C (xAi i)) (((hI i (mem_univ i)).map sl).side A)
  have key := round hP hM (side_self A C xA) (hQ.map sl) hF (side_self B C id) hε hE
    ((dev_out_le P Q C sl hsl).trans hD)
    (condMinEnt_mono hkx hP (condMinEnt_pair hP _ (card_pi_le t hρ) hX))
  obtain ⟨π, hπ⟩ := hZ
  refine le_trans (dev_le_of_ae (fun p => (π p.1.1, p.1.2, p.2)) fun ω _ => ?_) key
  simp [hπ ω]

section ACB

variable (Qt σt ρt σ1t ρ1t : ℕ → Type) [∀ j, Fintype (Qt j)] [∀ j, DecidableEq (Qt j)]
  [∀ j, Nonempty (Qt j)] [∀ j, Fintype (σt j)] [∀ j, DecidableEq (σt j)] [∀ j, Nonempty (σt j)]
  [∀ j, Fintype (ρt j)] [∀ j, DecidableEq (ρt j)] [∀ j, Nonempty (ρt j)]
  [∀ j, Fintype (σ1t j)] [∀ j, DecidableEq (σ1t j)] [∀ j, Nonempty (σ1t j)]
  [∀ j, Fintype (ρ1t j)] [∀ j, DecidableEq (ρ1t j)] [∀ j, Nonempty (ρ1t j)]
  (Ew : ∀ j, νX → σt j → ρt j) (Eq : ∀ j, Qt j → ρt j → σ1t j) (Ew1 : ∀ j, νX → σ1t j → ρ1t j)
  (Ey : ∀ j, νY → ρt j → Qt (j + 1)) (Ey1 : ∀ j, νY → ρ1t j → Qt (j + 1))
  (sl : ∀ j, Qt j → σt j) (init : νY → Qt 0) {σf ρf : Type} (Ef : νX → σf → ρf)

/-- **The correlation breaker with advice** ([Chattopadhyay16, Algorithm 2], followed by a last
extraction): `Q_0 = Slice(y)`, `2ℓ` halves of flip-flops driven by the advice `z`, then
`Ext(x, Slice(Q_{2ℓ}))`. -/
def acb {ℓ : ℕ} (slf : Qt (2 * ℓ) → σf) (x : νX) (y : νY) (z : Fin ℓ → Bool) : ρf :=
  Ef x (slf (chain Qt σt ρt σ1t ρ1t Ew Eq Ew1 Ey Ey1 sl (advBits z) x y (init y) (2 * ℓ)))

variable {Qt σt ρt σ1t ρ1t Ew Eq Ew1 Ey Ey1 sl init}

set_option maxHeartbeats 400000 in
/-- **Correlation breaker with advice, `t` copies** (abstract parameters). Let `A ↔ Z0 ↔ B`, let
`X = xA(A)` have `H̃∞(X | Z0) ≥ kx0` and let `Y = yB(B)` be `δ`-close to uniform given `Z0`; the
copies `X^i = xAi_i(A)`, `Y^i = yBi_i(B)` are arbitrary, and the advice strings `zi i` differ
from `z`. Then the output is close to uniform given `Z0`, the outputs of all copies and all the
variables of `Y`'s side (strong form, as in [Li23, Definition 3.4]). The distance after `j`
halves is `D j = 3^j · 2δ + (3^j - 1) · 2e` with `e = ε + 2^{-s0}` (unnormalised: times the
mass). -/
theorem acb_spec [Fintype σf] [DecidableEq σf] [Fintype ρf] [DecidableEq ρf] [Nonempty σf]
    [Nonempty ρf] [Fintype ζ0] [DecidableEq ζ0] {ℓ : ℕ} {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {A : Ω → α} {B : Ω → β} {Z0 : Ω → ζ0} (hM : Markov P A Z0 B)
    (xA : α → νX) (xAi : Fin t → α → νX) (yB : β → νY) (yBi : Fin t → β → νY)
    (z : Fin ℓ → Bool) (zi : Fin t → Fin ℓ → Bool) (hz : ∀ i, zi i ≠ z)
    {kw kq kyE mr ms nq kx ky : ℕ → ℝ} {ε s0 δ kx0 ny kf mf : ℝ} (hε : 0 ≤ ε)
    (hEw : ∀ j < 2 * ℓ, IsSExt (Ew j) (kw j) ε) (hEq : ∀ j < 2 * ℓ, IsSExt (Eq j) (kq j) ε)
    (hEw1 : ∀ j < 2 * ℓ, IsSExt (Ew1 j) (kw j) ε) (hEy : ∀ j < 2 * ℓ, IsSExt (Ey j) (kyE j) ε)
    (hEy1 : ∀ j < 2 * ℓ, IsSExt (Ey1 j) (kyE j) ε) (hEf : IsSExt Ef kf ε)
    (slf : Qt (2 * ℓ) → σf)
    (hsl : ∀ j < 2 * ℓ, ∀ r', ((univ.filter fun q => sl j q = r').card : ℝ) *
      Fintype.card (σt j) = Fintype.card (Qt j))
    (hinit : ∀ r', ((univ.filter fun y => init y = r').card : ℝ) * Fintype.card (Qt 0) =
      Fintype.card νY)
    (hslf : ∀ r', ((univ.filter fun q => slf q = r').card : ℝ) * Fintype.card σf =
      Fintype.card (Qt (2 * ℓ)))
    (hρ : ∀ j < 2 * ℓ, (Fintype.card (ρt j) : ℝ) ≤ 2 ^ mr j)
    (hσ : ∀ j < 2 * ℓ, (Fintype.card (σt j) : ℝ) ≤ 2 ^ ms j)
    (hρ1 : ∀ j < 2 * ℓ, (Fintype.card (ρ1t j) : ℝ) ≤ 2 ^ mr j)
    (hσ1 : ∀ j < 2 * ℓ, (Fintype.card (σ1t j) : ℝ) ≤ 2 ^ ms j)
    (hQc : ∀ j ≤ 2 * ℓ, (Fintype.card (Qt j) : ℝ) = 2 ^ nq j)
    (hYc : (Fintype.card νY : ℝ) = 2 ^ ny) (hρf : (Fintype.card ρf : ℝ) ≤ 2 ^ mf)
    (hmr : ∀ j < 2 * ℓ, 0 ≤ mr j) (hms : ∀ j < 2 * ℓ, 0 ≤ ms j)
    (hnq : ∀ j < 2 * ℓ, 0 ≤ nq j)
    (hX : CondMinEnt P (fun ω => xA (A ω)) Z0 kx0)
    (hY : dev P (fun ω => yB (B ω)) Z0 ≤ δ)
    (hmass : ∀ j < 2 * ℓ, 2 * (3 ^ j * (2 * δ) + (3 ^ j - 1) * (2 * ((ε + 2 ^ (-s0)) * mass P)))
      + δ ≤ mass P)
    (hδ : 2 * δ ≤ mass P)
    (hkx0 : kx 0 ≤ kx0 - 1) (hky0 : ky 0 ≤ ny - 2)
    (hkxs : ∀ j < 2 * ℓ, kx (j + 1) ≤ kx j - (2 * mr j + 4 * t * mr j))
    (hkys : ∀ j < 2 * ℓ, ky (j + 1) ≤
      ky j - ((1 + t) * nq j + 2 * (ms j + t * ms j) + t * nq (j + 1)))
    (hkx : ∀ j < 2 * ℓ, kw j + s0 ≤ kx j - (mr j + 2 * t * mr j) - 1)
    (hkq : ∀ j < 2 * ℓ, kq j + s0 ≤ nq j - 2 - (ms j + t * ms j))
    (hky : ∀ j < 2 * ℓ, kyE j + s0 ≤
      ky j - ((1 + t) * nq j + 2 * (ms j + t * ms j) + t * nq (j + 1)) - 1)
    (hkf : kf + s0 ≤ kx (2 * ℓ) - t * mf) :
    dev P (fun ω => acb Qt σt ρt σ1t ρ1t Ew Eq Ew1 Ey Ey1 sl init Ef slf (xA (A ω)) (yB (B ω)) z)
      (fun ω => (Z0 ω, (fun i => acb Qt σt ρt σ1t ρ1t Ew Eq Ew1 Ey Ey1 sl init Ef slf (xAi i (A ω))
        (yBi i (B ω)) (zi i)), B ω)) ≤
      (ε + 2 ^ (-s0)) * mass P +
        (3 ^ (2 * ℓ) * (2 * δ) + (3 ^ (2 * ℓ) - 1) * (2 * ((ε + 2 ^ (-s0)) * mass P))) + δ := by
  -- proceed as if `Y` were uniform
  obtain ⟨w, hw, hloss, hMw, hYent⟩ := exists_cap hP hM (fun b _ => yB b) (fun _ => rfl) hY hδ
  set P' : Ω → ℝ := fun ω => P ω * w (B ω) (Z0 ω) with hP'
  have h0' : ∀ ω, 0 ≤ P' ω := fun ω => mul_nonneg (hP ω) (hw _ _).1
  have h1' : ∀ ω, P' ω ≤ P ω := fun ω => mul_le_of_le_one_right (hP ω) (hw _ _).2
  have hmP : mass P ≤ 2 * mass P' := by linarith
  have hmP' : mass P' ≤ mass P := sum_le_sum fun ω _ => h1' ω
  rw [hYc, Real.logb_rpow (by norm_num) (by norm_num)] at hYent
  have he : 0 ≤ ε + 2 ^ (-s0) := by positivity
  have hem : (ε + 2 ^ (-s0)) * mass P' ≤ (ε + 2 ^ (-s0)) * mass P :=
    mul_le_mul_of_nonneg_left hmP' he
  set D : ℕ → ℝ := fun j => 3 ^ j * (2 * δ) + (3 ^ j - 1) * (2 * ((ε + 2 ^ (-s0)) * mass P))
    with hD
  -- the invariant at the start, on the smaller weights
  have h0 : FFInv P' A B Z0 (fun ω => xA (A ω)) (fun ω => yB (B ω))
      (fun ω => init (yB (B ω))) (fun i ω => init (yBi i (B ω))) ∅ (D 0) (kx 0) (ky 0) := by
    refine ⟨ζ0, inferInstance, inferInstance, Z0, hMw, ⟨id, fun _ => rfl⟩,
      side_self B Z0 (fun b => init (yB b)), fun i => side_self B Z0 (fun b => init (yBi i b)),
      fun i hi => absurd hi (Finset.notMem_empty i), ?_, ?_, ?_⟩
    · refine (dev_out_le P' _ Z0 init hinit).trans ((dev_le_weights h1' _ Z0).trans ?_)
      simp only [hD, pow_zero, one_mul, sub_self, zero_mul, add_zero]; linarith
    · exact condMinEnt_mono hkx0 h0' (condMinEnt_le_weights h0' h1' hmP hX)
    · exact condMinEnt_mono hky0 h0' hYent
  have hchain := chain_inv (Qt := Qt) (σt := σt) (ρt := ρt) (σ1t := σ1t) (ρ1t := ρ1t) Ew Eq Ew1
    Ey Ey1 sl h0' xA xAi yB yBi
    (fun ω => init (yB (B ω))) (fun i ω => init (yBi i (B ω))) (advBits z)
    (fun i => advBits (zi i)) hε (2 * ℓ) hEw hEq hEw1 hEy hEy1 hsl hρ hσ hρ1 hσ1 hQc hmr hms hnq
    (fun j hj => by have := hmass j hj; linarith)
    (fun j hj => by simp only [hD, pow_succ]; nlinarith)
    hkxs hkys hkx hkq hky h0
  rw [brokenSet_eq_univ z zi hz] at hchain
  have key := final_out h0' xA xAi hε hEf hslf hρf hkf hchain
  have := dev_le_weights' h1'
    (fun ω => acb Qt σt ρt σ1t ρ1t Ew Eq Ew1 Ey Ey1 sl init Ef slf (xA (A ω)) (yB (B ω)) z)
    (fun ω => (Z0 ω, (fun i => acb Qt σt ρt σ1t ρ1t Ew Eq Ew1 Ey Ey1 sl init Ef slf (xAi i (A ω))
        (yBi i (B ω)) (zi i)), B ω))
  refine this.trans ?_
  have key' : dev P' (fun ω => acb Qt σt ρt σ1t ρ1t Ew Eq Ew1 Ey Ey1 sl init Ef slf (xA (A ω)) (yB (B ω)) z)
      (fun ω => (Z0 ω, (fun i => acb Qt σt ρt σ1t ρ1t Ew Eq Ew1 Ey Ey1 sl init Ef slf (xAi i (A ω))
        (yBi i (B ω)) (zi i)), B ω)) ≤ (ε + 2 ^ (-s0)) * mass P' + D (2 * ℓ) := key
  linarith

end ACB

end Prob
