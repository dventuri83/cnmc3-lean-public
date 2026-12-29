/-
# The look-ahead chain of [Li17, Section 3] (variant)

Sources: `Z` on the side `A` (close to uniform given `C`) and `Y` on the side `B` (min-entropy
given `C`). The chain: `σ₀ = sl(Z)`, `r_j = H(Y, σ_j)`, `σ_{j+1} = BH(Z, r_j)`; the tampered chain
is computed in the same way from `Z', Y'`.

`chain_spec` ([Li17, Lemma 3.1], one direction): every `r_j` is close to uniform given `C`, the
earlier `r_i, r'_i` (`i < j`), and any further variable `F` of the side `A`. The proof fixes, in
order, `σ_j, σ'_j` (side `A`) and `r_j, r'_j` (side `B`), one `round` per half step, after capping
`Z` once (`exists_cap`); `F` is added at the end by `dev_add_other`, and the `σ`'s are dropped.
-/
import Pseudorandom.Li17.Tree

open Finset

namespace Prob

section Chain

variable {Ω νZ νY σT ρT : Type}

/-- The seeds of the chain. -/
def chainS (sl : νZ → σT) (H : νY → σT → ρT) (BH : νZ → ρT → σT) (Z : Ω → νZ) (Y : Ω → νY) :
    ℕ → Ω → σT
  | 0 => fun ω => sl (Z ω)
  | j + 1 => fun ω => BH (Z ω) (H (Y ω) (chainS sl H BH Z Y j ω))

/-- The outputs of the chain. -/
def chainR (sl : νZ → σT) (H : νY → σT → ρT) (BH : νZ → ρT → σT) (Z : Ω → νZ) (Y : Ω → νY)
    (j : ℕ) (ω : Ω) : ρT :=
  H (Y ω) (chainS sl H BH Z Y j ω)

end Chain

variable {Ω α β ζ φ γ νZ νY σT ρT ν σ ρ : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ζ] [DecidableEq ζ] [Fintype φ] [DecidableEq φ]
  [Fintype γ] [DecidableEq γ]
  [Fintype νZ] [DecidableEq νZ] [Fintype νY] [DecidableEq νY] [Fintype σT] [DecidableEq σT]
  [Fintype ρT] [DecidableEq ρT] [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  [Fintype ρ] [DecidableEq ρ]

/-- A round in which only the seed's side is fixed afterwards. -/
lemma round1 [Nonempty ν] [Nonempty σ] [Nonempty ρ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω)
    {A : Ω → α} {K : Ω → ζ} {B : Ω → β} (hM : Markov P A K B) {X : Ω → ν} (hX : Side A K X)
    {S : Ω → σ} (hS : Side B K S) {G : Ω → γ} (hG : Side B K G)
    {E : ν → σ → ρ} {k s ε D : ℝ} (hε : 0 ≤ ε) (hE : IsSExt E k ε) (hD : dev P S K ≤ D)
    (hH : CondMinEnt P X K (k + s)) :
    dev P (fun ω => E (X ω) (S ω)) (fun ω => (K ω, G ω)) ≤ (ε + 2 ^ (-s)) * mass P + D := by
  have key := round hP hM hX hS (F := fun _ => ()) ⟨fun _ _ => (), fun _ => rfl⟩ hG hε hE hD
    (condMinEnt_of_fn (fun z => (z, ())) (fun _ => rfl) hH)
  exact le_trans (dev_le_of_ae (fun p : (ζ × Unit) × γ => (p.1.1, p.2)) fun _ _ => rfl) key

lemma maskR_zero {N : ℕ} {τ : Type} (R R' : ℕ → Ω → τ) (d : τ) (ω : Ω) :
    maskR N R R' d 0 ω = fun _ => (d, d) := by
  funext i; simp [maskR]

lemma card_pair_le {τ : Type} [Fintype τ] {m : ℝ} (h : (Fintype.card τ : ℝ) ≤ 2 ^ m) :
    (Fintype.card (τ × τ) : ℝ) ≤ 2 ^ (2 * m) := by
  rw [Fintype.card_prod, Nat.cast_mul, show 2 * m = m + m by ring,
    Real.rpow_add (by norm_num)]
  exact mul_le_mul h h (Nat.cast_nonneg _) (by positivity)

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **The look-ahead chain** ([Li17, Lemma 3.1], variant). -/
theorem chain_spec [Nonempty νZ] [Nonempty νY] [Nonempty σT] [Nonempty ρT] {P : Ω → ℝ}
    (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β} {C : Ω → ζ} (hM : Markov P A C B)
    {Z Z' : Ω → νZ} (hZ : Side A C Z) (hZ' : Side A C Z') {Y Y' : Ω → νY} (hY : Side B C Y)
    (hY' : Side B C Y') {sl : νZ → σT}
    (hsl : ∀ r', ((univ.filter fun v => sl v = r').card : ℝ) * Fintype.card σT = Fintype.card νZ)
    {H : νY → σT → ρT} {BH : νZ → ρT → σT} {e s kH kB DZ nZ kY mσ mρ : ℝ} (he : 0 ≤ e)
    (hEH : IsSExt H kH e) (hEB : IsSExt BH kB e) (hcZ : (Fintype.card νZ : ℝ) = 2 ^ nZ)
    (hcσ : (Fintype.card σT : ℝ) ≤ 2 ^ mσ) (hcρ : (Fintype.card ρT : ℝ) ≤ 2 ^ mρ)
    (hmσ : 0 ≤ mσ) (hmρ : 0 ≤ mρ) (hZd : dev P Z C ≤ DZ) (h2 : 2 * DZ ≤ mass P)
    (hYe : CondMinEnt P Y C kY) {J Nr : ℕ} (hNr : J + 1 ≤ Nr) (dr : ρT)
    (hkH : kH + s ≤ kY - 1 - 2 * J * mρ) (hkB : kB + s ≤ nZ - 2 - 2 * (J + 1) * mσ) :
    ∀ j ≤ J, ∀ {φ : Type} [Fintype φ] [DecidableEq φ] (F : Ω → φ), Side A C F →
      dev P (chainR sl H BH Z Y j) (fun ω => ((C ω, F ω),
        maskR Nr (chainR sl H BH Z Y) (chainR sl H BH Z' Y') dr j ω)) ≤
        (2 * j + 1) * ((e + 2 ^ (-s)) * mass P) + 3 * DZ := by
  set c := (e + 2 ^ (-s)) * mass P with hc
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (mass_nonneg hP)
  have hDZ : 0 ≤ DZ := (dev_nonneg _ _ _).trans hZd
  set Nσ := J + 1 with hNσ
  set σs := chainS sl H BH Z Y with hσs
  set σs' := chainS sl H BH Z' Y' with hσs'
  set rs := chainR sl H BH Z Y with hrs
  set rs' := chainR sl H BH Z' Y' with hrs'
  obtain dσ : σT := Classical.arbitrary σT
  set Kr : ℕ → Ω → ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT)) :=
    fun j ω => (C ω, (maskR Nσ σs σs' dσ j ω, maskR Nr rs rs' dr j ω)) with hKr
  set Kσ : ℕ → Ω → ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT)) :=
    fun j ω => (C ω, (maskR Nσ σs σs' dσ (j + 1) ω, maskR Nr rs rs' dr j ω)) with hKσ
  -- the cap of `Z`
  obtain ⟨gZ, hgZ⟩ := hZ
  obtain ⟨w, hw, hloss, hMw, hent⟩ := exists_cap hP (markov_symm hM) gZ hgZ hZd h2
  set P' : Ω → ℝ := fun ω => P ω * w (A ω) (C ω) with hP'
  have h0' : ∀ ω, 0 ≤ P' ω := fun ω => mul_nonneg (hP ω) (hw _ _).1
  have h1' : ∀ ω, P' ω ≤ P ω := fun ω => mul_le_of_le_one_right (hP ω) (hw _ _).2
  have hmass' : mass P' ≤ mass P := sum_le_sum fun ω _ => h1' ω
  have hM' : Markov P' A C B := markov_symm hMw
  have hlog : Real.logb 2 (Fintype.card νZ) = nZ := by
    rw [hcZ, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog] at hent
  have hZ : Side A C Z := ⟨gZ, hgZ⟩
  -- the two equivalences of conditionings
  set f1 : ℕ → (ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT))) × (σT × σT) →
      ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT)) :=
    fun j p => (p.1.1, (extend1 dσ j p.1.2.1 p.2, p.1.2.2)) with hf1
  set f2 : ℕ → (ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT))) × (ρT × ρT) →
      ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT)) :=
    fun j p => (p.1.1, (p.1.2.1, extend1 dr j p.1.2.2 p.2)) with hf2
  have E1 : ∀ j ω, Kσ j ω = f1 j (Kr j ω, (σs j ω, σs' j ω)) := by
    intro j ω
    show (C ω, (maskR Nσ σs σs' dσ (j + 1) ω, maskR Nr rs rs' dr j ω)) =
      (C ω, (extend1 dσ j (maskR Nσ σs σs' dσ j ω) (σs j ω, σs' j ω), maskR Nr rs rs' dr j ω))
    rw [← maskR_add1]
  have G1 : ∀ j (hj : j < Nσ), ∀ ω, (Kr j ω, (σs j ω, σs' j ω)) =
      (fun q : ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT)) =>
        ((q.1, (restrictM dσ j q.2.1, q.2.2)), q.2.1 ⟨j, hj⟩)) (Kσ j ω) := by
    intro j hj ω
    show ((C ω, (maskR Nσ σs σs' dσ j ω, maskR Nr rs rs' dr j ω)), (σs j ω, σs' j ω)) =
      ((C ω, (restrictM dσ j (maskR Nσ σs σs' dσ (j + 1) ω), maskR Nr rs rs' dr j ω)),
        maskR Nσ σs σs' dσ (j + 1) ω ⟨j, hj⟩)
    rw [maskR_apply (by omega), ← maskR_restrict (by omega)]
  have E2 : ∀ j ω, Kr (j + 1) ω = f2 j (Kσ j ω, (rs j ω, rs' j ω)) := by
    intro j ω
    show (C ω, (maskR Nσ σs σs' dσ (j + 1) ω, maskR Nr rs rs' dr (j + 1) ω)) =
      (C ω, (maskR Nσ σs σs' dσ (j + 1) ω, extend1 dr j (maskR Nr rs rs' dr j ω)
        (rs j ω, rs' j ω)))
    rw [← maskR_add1]
  have G2 : ∀ j (hj : j < Nr), ∀ ω, (Kσ j ω, (rs j ω, rs' j ω)) =
      (fun q : ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT)) =>
        ((q.1, (q.2.1, restrictM dr j q.2.2)), q.2.2 ⟨j, hj⟩)) (Kr (j + 1) ω) := by
    intro j hj ω
    show ((C ω, (maskR Nσ σs σs' dσ (j + 1) ω, maskR Nr rs rs' dr j ω)), (rs j ω, rs' j ω)) =
      ((C ω, (maskR Nσ σs σs' dσ (j + 1) ω, restrictM dr j (maskR Nr rs rs' dr (j + 1) ω))),
        maskR Nr rs rs' dr (j + 1) ω ⟨j, hj⟩)
    rw [maskR_apply (by omega), ← maskR_restrict (by omega)]
  -- determined and side variables
  have dKr : ∀ j, Det (Kr j) C := fun j => ⟨fun p => p.1, fun _ => rfl⟩
  have dKσ : ∀ j, Det (Kσ j) C := fun j => ⟨fun p => p.1, fun _ => rfl⟩
  have sσ : ∀ j, j ≤ Nr → Side A (Kr j) (σs j) := by
    intro j hj
    cases j with
    | zero => exact (hZ.map sl).refine (dKr 0)
    | succ j =>
      refine ⟨fun a k => BH (gZ a k.1) (k.2.2 ⟨j, by omega⟩).1, fun ω => ?_⟩
      show BH (Z ω) (H (Y ω) (σs j ω)) = BH (gZ (A ω) (C ω))
        (maskR Nr rs rs' dr (j + 1) ω ⟨j, by omega⟩).1
      rw [maskR_apply (by omega), hgZ]; rfl
  have sσ' : ∀ j, j ≤ Nr → Side A (Kr j) (σs' j) := by
    obtain ⟨gZ', hgZ'⟩ := hZ'
    intro j hj
    cases j with
    | zero => exact (Side.map sl ⟨gZ', hgZ'⟩).refine (dKr 0)
    | succ j =>
      refine ⟨fun a k => BH (gZ' a k.1) (k.2.2 ⟨j, by omega⟩).2, fun ω => ?_⟩
      show BH (Z' ω) (H (Y' ω) (σs' j ω)) = BH (gZ' (A ω) (C ω))
        (maskR Nr rs rs' dr (j + 1) ω ⟨j, by omega⟩).2
      rw [maskR_apply (by omega), hgZ']; rfl
  have sr : ∀ j, j < Nσ → Side B (Kσ j) (rs j) := by
    obtain ⟨gY, hgY⟩ := hY
    intro j hj
    refine ⟨fun b k => H (gY b k.1) (k.2.1 ⟨j, hj⟩).1, fun ω => ?_⟩
    show H (Y ω) (σs j ω) = H (gY (B ω) (C ω)) (maskR Nσ σs σs' dσ (j + 1) ω ⟨j, hj⟩).1
    rw [maskR_apply (by omega), hgY]
  have sr' : ∀ j, j < Nσ → Side B (Kσ j) (rs' j) := by
    obtain ⟨gY', hgY'⟩ := hY'
    intro j hj
    refine ⟨fun b k => H (gY' b k.1) (k.2.1 ⟨j, hj⟩).2, fun ω => ?_⟩
    show H (Y' ω) (σs' j ω) = H (gY' (B ω) (C ω)) (maskR Nσ σs σs' dσ (j + 1) ω ⟨j, hj⟩).2
    rw [maskR_apply (by omega), hgY']
  -- Markov for `Kσ j` from `Kr j`
  have mσ1 : ∀ {Q : Ω → ℝ}, (∀ ω, 0 ≤ Q ω) → ∀ j, j < Nσ → j ≤ Nr →
      Markov Q A (Kr j) B → Markov Q A (Kσ j) B := by
    intro Q hQ j hj hj' hMQ
    exact markov_congr (f1 j) (fun q : ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT)) =>
        ((q.1, (restrictM dσ j q.2.1, q.2.2)), q.2.1 ⟨j, hj⟩)) (E1 j) (G1 j hj)
      (markov_addA hQ hMQ ((sσ j hj').app2 Prod.mk (sσ' j hj')))
  have mr1 : ∀ {Q : Ω → ℝ}, (∀ ω, 0 ≤ Q ω) → ∀ j, j < Nσ → j < Nr →
      Markov Q A (Kσ j) B → Markov Q A (Kr (j + 1)) B := by
    intro Q hQ j hj hj' hMQ
    exact markov_congr (f2 j) (fun q : ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT)) =>
        ((q.1, (q.2.1, restrictM dr j q.2.2)), q.2.2 ⟨j, hj'⟩)) (E2 j) (G2 j hj')
      (markov_addB hQ hMQ ((sr j hj).app2 Prod.mk (sr' j hj)))
  -- the output bound from the invariant
  have out : ∀ j, j ≤ J → dev P' (σs j) (Kr j) ≤ 2 * j * c + 2 * DZ →
      CondMinEnt P' Y (Kr j) (kY - 1 - 2 * j * mρ) → Markov P' A (Kr j) B →
      dev P' (rs j) (Kσ j) ≤ (2 * j + 1) * c + 2 * DZ := by
    intro j hj hd hy hm
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
    have hH : CondMinEnt P' Y (Kr j) (kH + s) :=
      condMinEnt_mono (by nlinarith) h0' hy
    have key := round1 h0' (markov_symm hm) (hY.refine (dKr j)) (sσ j (by omega))
      ((sσ j (by omega)).app2 Prod.mk (sσ' j (by omega))) he hEH hd hH
    have := mul_le_mul_of_nonneg_left hmass' (show 0 ≤ e + 2 ^ (-s) by positivity)
    refine le_trans (dev_le_of_ae (f1 j) (fun ω _ => E1 j ω)) (key.trans ?_)
    nlinarith
  have hmassP' : mass P ≤ 2 * mass P' := by linarith
  -- the invariant
  have inv : ∀ j, j ≤ J → dev P' (σs j) (Kr j) ≤ 2 * j * c + 2 * DZ ∧
      CondMinEnt P' Z (Kr j) (nZ - 2 - 2 * j * mσ) ∧
      CondMinEnt P' Y (Kr j) (kY - 1 - 2 * j * mρ) ∧
      Markov P' A (Kr j) B ∧ Markov P A (Kr j) B := by
    set k0f : ζ → ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT)) :=
      fun z => (z, (fun _ => (dσ, dσ), fun _ => (dr, dr))) with hk0f
    have mk0 : ∀ ω, Kr 0 ω = k0f (C ω) := by
      intro ω
      show (C ω, (maskR Nσ σs σs' dσ 0 ω, maskR Nr rs rs' dr 0 ω)) = _
      rw [maskR_zero, maskR_zero]
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have a1 := dev_le_of_ae (P := P') (R := σs 0) k0f fun ω _ => mk0 ω
        have a2 := dev_le_weights h1' (σs 0) C
        have a3 : dev P (σs 0) C ≤ dev P Z C := dev_out_le P Z C sl hsl
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
        linarith
      · simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
        exact condMinEnt_of_fn k0f mk0 hent
      · simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
        exact condMinEnt_of_fn k0f mk0 (condMinEnt_le_weights h0' h1' hmassP' hYe)
      · exact markov_congr (C := C) (C' := Kr 0) k0f Prod.fst mk0 (fun _ => rfl) hM'
      · exact markov_congr (C := C) (C' := Kr 0) k0f Prod.fst mk0 (fun _ => rfl) hM
    | succ j ih =>
      intro hj
      obtain ⟨hd, hz, hy, hm', hm⟩ := ih (by omega)
      have hjσ : j < Nσ := by omega
      have hjr : j < Nr := by omega
      have hjJ : ((j : ℕ) : ℝ) + 1 ≤ J := by exact_mod_cast hj
      have hro := out j (by omega) hd hy hm'
      have hmσ' := mσ1 h0' j hjσ (by omega) hm'
      have hmσP := mσ1 hP j hjσ (by omega) hm
      -- `Z` given `Kσ j`
      have hzσ : CondMinEnt P' Z (Kσ j) (nZ - 2 - 2 * ((j : ℝ) + 1) * mσ) := by
        have := condMinEnt_pair h0' (fun ω => (σs j ω, σs' j ω)) (card_pair_le hcσ) hz
        refine condMinEnt_of_fn _ (E1 j) (condMinEnt_mono (le_of_eq (by ring)) h0' this)
      -- `Y` given `Kσ j`
      have hyσ : CondMinEnt P' Y (Kσ j) (kY - 1 - 2 * j * mρ) :=
        condMinEnt_of_fn _ (E1 j) (cme_other h0' (markov_symm hm') (hY.refine (dKr j))
          ((sσ j (by omega)).app2 Prod.mk (sσ' j (by omega))) hy)
      have hH : CondMinEnt P' Z (Kσ j) (kB + s) :=
        condMinEnt_mono (by nlinarith) h0' hzσ
      have key := round1 h0' hmσ' (hZ.refine (dKσ j)) (sr j hjσ)
        ((sr j hjσ).app2 Prod.mk (sr' j hjσ)) he hEB hro hH
      have hmc := mul_le_mul_of_nonneg_left hmass' (show 0 ≤ e + 2 ^ (-s) by positivity)
      refine ⟨?_, ?_, ?_, mr1 h0' j hjσ hjr hmσ', mr1 hP j hjσ hjr hmσP⟩
      · refine le_trans (dev_le_of_ae (f2 j) (fun ω _ => E2 j ω)) (key.trans ?_)
        push_cast; nlinarith
      · push_cast
        refine condMinEnt_of_fn _ (E2 j) ?_
        exact cme_other h0' hmσ' (hZ.refine (dKσ j)) ((sr j hjσ).app2 Prod.mk (sr' j hjσ)) hzσ
      · push_cast
        have := condMinEnt_pair h0' (fun ω => (rs j ω, rs' j ω)) (card_pair_le hcρ) hyσ
        exact condMinEnt_of_fn _ (E2 j) (condMinEnt_mono (le_of_eq (by ring)) h0' this)
  -- conclusion
  intro j hj φ _ _ F hF
  obtain ⟨hd, -, hy, hm', hm⟩ := inv j hj
  have hro := out j hj hd hy hm'
  have hmσP := mσ1 hP j (by omega) (by omega) hm
  have back := dev_le_weights' h1' (rs j) (Kσ j)
  have hadd := dev_add_other hP hmσP (sr j (by omega)) (hF.refine (dKσ j))
  have a1 : dev P (rs j) (fun ω => ((C ω, F ω), maskR Nr rs rs' dr j ω)) ≤
      dev P (rs j) (fun ω => (Kσ j ω, F ω)) :=
    dev_le_of_ae (fun p : (ζ × ((Fin Nσ → σT × σT) × (Fin Nr → ρT × ρT))) × φ =>
      ((p.1.1, p.2), p.1.2.2)) fun _ _ => rfl
  linarith

end Prob
