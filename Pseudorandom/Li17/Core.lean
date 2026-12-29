/-
# The correlation breaker of [Li17, Lemma 5.3] (variant), abstract form

`core_spec`: the output of the construction is close to uniform given its tampered copy and all of
the `y`-side (`B`), for independent sides `A` (the `x`-side, with its tampered copy) and `B`.
The functions are parameters here (seeded extractors, the inner product, slices); their properties
are hypotheses, discharged for the concrete functions in `Family.lean`.

The proof ([Li17, proof of Lemma 5.3]):
* world 1: fix `(Y₁, Y₁')`; `Z` is on the `x`-side and close to uniform: the R-chain and `R♯`;
* world 2: fix `(X₁, X₁')`: the S-chain and `S♯`;
* world 0: `C₀ = ((X₁, X₁'), (Y₁, Y₁'))`; the bounds of worlds 1, 2 hold with this conditioning
  (the added variables are on the other side, `chain_spec` takes them as `F`);
* level 0 (`level0_spec`), the merging tree (`tree_spec`), the caps of `R♯, S♯` at `C₀`, the
  growth (`grow_spec`) and a prefix.
-/
import Pseudorandom.Li17.Level0

open Finset

namespace Prob

section ChainSide

variable {Ω α ζ νZ νY σT ρT : Type}

lemma chain_side {W : Ω → α} {C : Ω → ζ} {sl : νZ → σT} {H : νY → σT → ρT} {BH : νZ → ρT → σT}
    {Z : Ω → νZ} {Y : Ω → νY} (hZ : Side W C Z) (hY : Side W C Y) (k : ℕ) :
    Side W C (chainS sl H BH Z Y k) ∧ Side W C (chainR sl H BH Z Y k) := by
  induction k with
  | zero =>
    have h0 : Side W C (chainS sl H BH Z Y 0) := hZ.map sl
    exact ⟨h0, Side.app2 H hY h0⟩
  | succ k ih =>
    have h1 : Side W C (chainS sl H BH Z Y (k + 1)) := Side.app2 BH hZ ih.2
    exact ⟨h1, Side.app2 H hY h1⟩

end ChainSide

section RowsSide

variable {Ω π ζ νV σ1 ρN νO νT νR νS : Type}

lemma rows_side {W : Ω → π} {C : Ω → ζ} {sl : νV → σ1} {Ew : νR → σ1 → ρN} {Eq : νV → ρN → νO}
    {Er : νR → νO → νT} {Es : νS → νT → νV} {V0 : ℕ → Ω → νV} {R : ℕ → Ω → νR}
    {S : ℕ → Ω → νS} (hV : ∀ i, Side W C (V0 i)) :
    ∀ j, (∀ k ≤ 2 * j, Side W C (R k)) → (∀ k ≤ j, Side W C (S k)) →
      ∀ i, Side W C (rows sl Ew Eq Er Es V0 R S j i) := by
  intro j
  induction j with
  | zero => intro _ _ i; exact hV i
  | succ j ih =>
    intro hR hS i
    obtain ⟨g1, hg1⟩ := ih (fun k hk => hR k (by omega)) (fun k hk => hS k (by omega)) (2 * i)
    obtain ⟨g2, hg2⟩ := ih (fun k hk => hR k (by omega)) (fun k hk => hS k (by omega)) (2 * i + 1)
    obtain ⟨g3, hg3⟩ := hR (2 * j + 1) (by omega)
    obtain ⟨g4, hg4⟩ := hR (2 * j + 2) (by omega)
    obtain ⟨g5, hg5⟩ := hS (j + 1) le_rfl
    refine ⟨fun w c => mergeRow sl Ew Eq Er Es (g1 w c) (g2 w c) (g3 w c) (g4 w c) (g5 w c),
      fun ω => ?_⟩
    show mergeRow sl Ew Eq Er Es (rows sl Ew Eq Er Es V0 R S j (2 * i) ω)
      (rows sl Ew Eq Er Es V0 R S j (2 * i + 1) ω) (R (2 * j + 1) ω) (R (2 * j + 2) ω)
      (S (j + 1) ω) = _
    rw [hg1, hg2, hg3, hg4, hg5]

end RowsSide

lemma card_maskT_le {N : ℕ} {τ : Type} [Fintype τ] {m : ℝ} (h : (Fintype.card τ : ℝ) ≤ 2 ^ m) :
    (Fintype.card (Fin N → τ × τ) : ℝ) ≤ 2 ^ (2 * (N : ℝ) * m) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    show 2 * (N : ℝ) * m = (2 * m) * N by ring, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (card_pair_le h) N

variable {Ω α β νX1 νX2 νY1 νY2 νZ νZc νZs σR σS νRs νSs νOut σ1 ρN νO νT : Type}
  [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype νX1] [DecidableEq νX1] [Fintype νX2] [DecidableEq νX2] [Nonempty νX2]
  [Fintype νY1] [DecidableEq νY1] [Fintype νY2] [DecidableEq νY2] [Nonempty νY2]
  [Fintype νZ] [DecidableEq νZ] [Nonempty νZ] [Fintype νZc] [DecidableEq νZc] [Nonempty νZc]
  [Fintype νZs] [DecidableEq νZs] [Nonempty νZs]
  [Fintype σR] [DecidableEq σR] [Nonempty σR] [Fintype σS] [DecidableEq σS] [Nonempty σS]
  [Fintype νRs] [DecidableEq νRs] [Nonempty νRs] [Fintype νSs] [DecidableEq νSs] [Nonempty νSs]
  [Fintype νOut] [DecidableEq νOut] [Nonempty νOut]
  [Fintype σ1] [DecidableEq σ1] [Nonempty σ1] [Fintype ρN] [DecidableEq ρN] [Nonempty ρN]
  [Fintype νO] [DecidableEq νO] [Nonempty νO] [Fintype νT] [DecidableEq νT] [Nonempty νT]

/-- Bit strings. -/
abbrev BS (n : ℕ) := Fin n → Bool

lemma card_BS (n : ℕ) : (Fintype.card (BS n) : ℝ) = 2 ^ (n : ℝ) := by
  rw [Real.rpow_natCast]; simp [BS, Fintype.card_fun]


/-- The construction, on functions of `ω`. -/
noncomputable def coreOut {Ω νX1 νX2 νY1 νY2 νZ νZc νZs σR σS νRs νSs νOut σ1 ρN νO νT : Type}
    (zf : νX1 → νY1 → νZ) (pc : νZ → νZc) (ps : νZ → νZs)
    {nR nS : ℕ} (slR : νZc → σR) (HR : νY2 → σR → BS nR) (BHR : νZc → BS nR → σR)
    (slS : νZc → σS) (HS : νX2 → σS → BS nS) (BHS : νZc → BS nS → σS)
    (HsR : νY2 → νZs → νRs) (HsS : νX2 → νZs → νSs)
    (u ℓ : ℕ) {aL bL : ℕ → ℕ} (sl : BS (aL 0) → σ1) (Ew : BS nR → σ1 → ρN)
    (Eq : BS (aL 0) → ρN → νO) (Er : BS nR → νO → νT) (Es : BS nS → νT → BS (aL 0))
    (ER : ∀ j, νRs → BS (aL j) → BS (bL j)) (ES : ∀ j, νSs → BS (bL j) → BS (aL (j + 1)))
    (J : ℕ) (pre : BS (aL (J + 1)) → νOut)
    (X1 : Ω → νX1) (X2 : Ω → νX2) (Y1 : Ω → νY1) (Y2 : Ω → νY2) (adv : ℕ → Bool) : Ω → νOut :=
  fun ω => pre (grow (fun j => BS (aL j)) (fun j => BS (bL j)) ER ES
    (rows sl Ew Eq Er Es
      (fun i ω => acbBits 1 1 u (aL 0) nS nR
        (chainR slS HS BHS (fun ω => pc (zf (X1 ω) (Y1 ω))) X2 0 ω)
        (chainR slR HR BHR (fun ω => pc (zf (X1 ω) (Y1 ω))) Y2 0 ω) (bit1 (adv i)))
      (chainR slR HR BHR (fun ω => pc (zf (X1 ω) (Y1 ω))) Y2)
      (chainR slS HS BHS (fun ω => pc (zf (X1 ω) (Y1 ω))) X2) ℓ 0)
    (fun ω => HsR (Y2 ω) (ps (zf (X1 ω) (Y1 ω)))) (fun ω => HsS (X2 ω) (ps (zf (X1 ω) (Y1 ω))))
    (J + 1) ω)

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 8000000 in
/-- **The correlation breaker, abstract form.** -/
theorem core_spec {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β}
    (hI : Indep P A B)
    -- the inputs: slices of the two sources and of their tampered copies
    (fx1 fx1' : α → νX1) (fx2 fx2' : α → νX2) (fy1 fy1' : β → νY1) (fy2 fy2' : β → νY2)
    -- the inner product and its two parts
    (zf : νX1 → νY1 → νZ) (pc : νZ → νZc) (ps : νZ → νZs)
    -- the two look-ahead chains
    {nR nS : ℕ} (slR : νZc → σR) (HR : νY2 → σR → BS nR) (BHR : νZc → BS nR → σR)
    (slS : νZc → σS) (HS : νX2 → σS → BS nS) (BHS : νZc → BS nS → σS)
    -- the two long sources
    (HsR : νY2 → νZs → νRs) (HsS : νX2 → νZs → νSs)
    -- the tree
    (u ℓ : ℕ) {aL bL : ℕ → ℕ} (sl : BS (aL 0) → σ1) (Ew : BS nR → σ1 → ρN)
    (Eq : BS (aL 0) → ρN → νO) (Er : BS nR → νO → νT) (Es : BS nS → νT → BS (aL 0))
    -- the growth and the output
    (ER : ∀ j, νRs → BS (aL j) → BS (bL j)) (ES : ∀ j, νSs → BS (bL j) → BS (aL (j + 1)))
    (J : ℕ) (pre : BS (aL (J + 1)) → νOut)
    -- the advice, padded
    (adv adv' : ℕ → Bool) {h0 : ℕ} (hh0 : h0 < 2 ^ ℓ) (hadv : adv h0 ≠ adv' h0)
    -- parameters
    {e s DZ kY2 kX2 nZc kHR kBR mσR kHS kBS mσS kRs kSs nRs nSs : ℝ} (he : 0 ≤ e)
    {mσ1 mN mO mT kw kq kr ks : ℝ} {kRx kSx : ℕ → ℝ}
    -- the inner product is close to uniform given either side's slices
    (hZ1 : dev P (fun ω => zf (fx1 (A ω)) (fy1 (B ω))) (fun ω => (fy1 (B ω), fy1' (B ω))) ≤ DZ)
    (hZ2 : dev P (fun ω => zf (fx1 (A ω)) (fy1 (B ω))) (fun ω => (fx1 (A ω), fx1' (A ω))) ≤ DZ)
    (hpc : ∀ r', ((univ.filter fun v => pc v = r').card : ℝ) * Fintype.card νZc =
      Fintype.card νZ)
    (hps : ∀ r', ((univ.filter fun v => ps v = r').card : ℝ) * Fintype.card νZs =
      Fintype.card νZ)
    (h2DZ : 2 * DZ ≤ mass P)
    -- entropy left in the second parts
    (hY2 : CondMinEnt P (fun ω => fy2 (B ω)) (fun ω => (fy1 (B ω), fy1' (B ω))) kY2)
    (hX2 : CondMinEnt P (fun ω => fx2 (A ω)) (fun ω => (fx1 (A ω), fx1' (A ω))) kX2)
    -- the R-chain
    (hslR : ∀ r', ((univ.filter fun v => slR v = r').card : ℝ) * Fintype.card σR =
      Fintype.card νZc)
    (hHR : IsSExt HR kHR e) (hBHR : IsSExt BHR kBR e) (hcZc : (Fintype.card νZc : ℝ) = 2 ^ nZc)
    (hcσR : (Fintype.card σR : ℝ) ≤ 2 ^ mσR) (hmσR : 0 ≤ mσR)
    (hkHR : kHR + s ≤ kY2 - 1 - 2 * ((2 * ℓ : ℕ) : ℝ) * nR)
    (hkBR : kBR + s ≤ nZc - 2 - 2 * (((2 * ℓ : ℕ) : ℝ) + 1) * mσR)
    -- the S-chain
    (hslS : ∀ r', ((univ.filter fun v => slS v = r').card : ℝ) * Fintype.card σS =
      Fintype.card νZc)
    (hHS : IsSExt HS kHS e) (hBHS : IsSExt BHS kBS e)
    (hcσS : (Fintype.card σS : ℝ) ≤ 2 ^ mσS) (hmσS : 0 ≤ mσS)
    (hkHS : kHS + s ≤ kX2 - 1 - 2 * (ℓ : ℝ) * nS)
    (hkBS : kBS + s ≤ nZc - 2 - 2 * ((ℓ : ℝ) + 1) * mσS)
    -- the long sources
    (hHsR : IsSExt HsR kRs e) (hkRs : kRs + s ≤ kY2) (hHsS : IsSExt HsS kSs e)
    (hkSs : kSs + s ≤ kX2)
    (hcRs : (Fintype.card νRs : ℝ) = 2 ^ nRs) (hcSs : (Fintype.card νSs : ℝ) = 2 ^ nSs)
    -- level 0
    (hlogX : Real.logb 2 nS ≤ u) (hlogY : Real.logb 2 nR ≤ u)
    (hX0n : nqL 1 1 u (aL 0) 0 ≤ nS) (hY0n : nqL 1 1 u (aL 0) 0 ≤ nR)
    (hkx0 : 2 + ∑ i ∈ range (2 * 1), (2 + 4 * (1 : ℕ)) * (2 * ((bB 1 1 u (aL 0) i : ℝ) + 1)) +
      6 * u + (1 + (1 : ℕ)) * (aL 0) ≤ nS - 2)
    (hny : 3 + 2 * ∑ i ∈ range (2 * 1), ((1 + (1 : ℕ)) * (nqL 1 1 u (aL 0) i : ℝ) +
      2 * (2 * ((bA 1 1 u (aL 0) i : ℝ) + 1) + (1 : ℕ) * (2 * ((bA 1 1 u (aL 0) i : ℝ) + 1))) +
      (1 : ℕ) * (nqL 1 1 u (aL 0) (i + 1) : ℝ)) + 3 * u ≤ nR)
    -- the tree
    (hsl : ∀ r', ((univ.filter fun v => sl v = r').card : ℝ) * Fintype.card σ1 =
      Fintype.card (BS (aL 0)))
    (hEw : IsSExt Ew kw e) (hEq : IsSExt Eq kq e) (hEr : IsSExt Er kr e) (hEs : IsSExt Es ks e)
    (hcσ1 : (Fintype.card σ1 : ℝ) ≤ 2 ^ mσ1) (hcN : (Fintype.card ρN : ℝ) ≤ 2 ^ mN)
    (hcO : (Fintype.card νO : ℝ) ≤ 2 ^ mO) (hcT : (Fintype.card νT : ℝ) ≤ 2 ^ mT)
    (hkw : kw + s ≤ nR - 2 - mN) (hkq : kq + s ≤ aL 0 - 2 - 2 * mσ1 - mO)
    (hkr : kr + s ≤ nR - 2 - mT) (hks : ks + s ≤ nS - 2 - aL 0)
    -- the growth
    (hER : ∀ j, IsSExt (ER j) (kRx j) e) (hES : ∀ j, IsSExt (ES j) (kSx j) e)
    (hkR : ∀ j ≤ J, kRx j + s ≤ (nRs - 3 - 2 * ((2 * ℓ + 1 : ℕ) : ℝ) * nR) -
      ∑ i ∈ range j, 2 * (bL i : ℝ) - bL j)
    (hkS : ∀ j ≤ J, kSx j + s ≤ (nSs - 2 - aL 0) -
      ∑ i ∈ range j, ((aL i : ℝ) + aL (i + 1)) - aL j - aL (j + 1))
    -- the output
    (hpre : ∀ r', ((univ.filter fun v => pre v = r').card : ℝ) * Fintype.card νOut =
      Fintype.card (BS (aL (J + 1))))
    -- smallness
    (hsm0 : 4 * 9 ^ 1 * ((((e + 2 ^ (-s)) * mass P + 3 * DZ) + ((e + 2 ^ (-s)) * mass P + 3 * DZ))
      + 2 * (2 : ℝ) ^ (-(u : ℝ)) * mass P) + (((e + 2 ^ (-s)) * mass P + 3 * DZ) +
      ((e + 2 ^ (-s)) * mass P + 3 * DZ)) ≤ mass P - ((e + 2 ^ (-s)) * mass P + 3 * DZ))
    (hsmT : ∀ j < ℓ, 4 * treeErr (9 ^ 1 * (4 * (2 : ℝ) ^ (-(u : ℝ)) * mass P +
      3 * (((e + 2 ^ (-s)) * mass P + 3 * DZ) + ((e + 2 ^ (-s)) * mass P + 3 * DZ))) +
      ((e + 2 ^ (-s)) * mass P + 3 * DZ)) (4 * (e + 2 ^ (-s)) * mass P)
      ((4 * ℓ + 1) * ((e + 2 ^ (-s)) * mass P) + 3 * DZ) j +
      4 * ((4 * ℓ + 1) * ((e + 2 ^ (-s)) * mass P) + 3 * DZ) ≤ mass P)
    (hcap : 12 * ((e + 2 ^ (-s)) * mass P + DZ) ≤ mass P) :
    dev P (coreOut zf pc ps slR HR BHR slS HS BHS HsR HsS u ℓ sl Ew Eq Er Es ER ES J pre
        (fun ω => fx1 (A ω)) (fun ω => fx2 (A ω)) (fun ω => fy1 (B ω)) (fun ω => fy2 (B ω)) adv)
      (fun ω => (coreOut zf pc ps slR HR BHR slS HS BHS HsR HsS u ℓ sl Ew Eq Er Es ER ES J pre
        (fun ω => fx1' (A ω)) (fun ω => fx2' (A ω)) (fun ω => fy1' (B ω)) (fun ω => fy2' (B ω))
        adv' ω, B ω)) ≤
      (2 * J + 2) * ((e + 2 ^ (-s)) * mass P) + treeErr (9 ^ 1 * (4 * (2 : ℝ) ^ (-(u : ℝ)) *
        mass P + 3 * (((e + 2 ^ (-s)) * mass P + 3 * DZ) + ((e + 2 ^ (-s)) * mass P + 3 * DZ))) +
        ((e + 2 ^ (-s)) * mass P + 3 * DZ)) (4 * (e + 2 ^ (-s)) * mass P)
        ((4 * ℓ + 1) * ((e + 2 ^ (-s)) * mass P) + 3 * DZ) ℓ +
      6 * ((e + 2 ^ (-s)) * mass P + DZ) := by
  set c := (e + 2 ^ (-s)) * mass P with hc
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (mass_nonneg hP)
  have hDZ0 : 0 ≤ DZ := (dev_nonneg _ _ _).trans hZ1
  -- notation
  set X1 : Ω → νX1 := fun ω => fx1 (A ω) with hX1d
  set X1' : Ω → νX1 := fun ω => fx1' (A ω) with hX1d'
  set X2 : Ω → νX2 := fun ω => fx2 (A ω) with hX2d
  set X2' : Ω → νX2 := fun ω => fx2' (A ω) with hX2d'
  set Y1 : Ω → νY1 := fun ω => fy1 (B ω) with hY1d
  set Y1' : Ω → νY1 := fun ω => fy1' (B ω) with hY1d'
  set Y2 : Ω → νY2 := fun ω => fy2 (B ω) with hY2d
  set Y2' : Ω → νY2 := fun ω => fy2' (B ω) with hY2d'
  set Z : Ω → νZ := fun ω => zf (X1 ω) (Y1 ω) with hZd
  set Zc : Ω → νZc := fun ω => pc (zf (X1 ω) (Y1 ω)) with hZcd
  set Zc' : Ω → νZc := fun ω => pc (zf (X1' ω) (Y1' ω)) with hZcd'
  set Zs : Ω → νZs := fun ω => ps (zf (X1 ω) (Y1 ω)) with hZsd
  set Zs' : Ω → νZs := fun ω => ps (zf (X1' ω) (Y1' ω)) with hZsd'
  set Cw1 : Ω → νY1 × νY1 := fun ω => (Y1 ω, Y1' ω) with hCw1
  set Cw2 : Ω → νX1 × νX1 := fun ω => (X1 ω, X1' ω) with hCw2
  set C0 : Ω → (νX1 × νX1) × (νY1 × νY1) := fun ω => (Cw2 ω, Cw1 ω) with hC0
  set rs := chainR slR HR BHR Zc Y2 with hrs
  set rs' := chainR slR HR BHR Zc' Y2' with hrs'
  set ss := chainR slS HS BHS Zc X2 with hss
  set ss' := chainR slS HS BHS Zc' X2' with hss'
  obtain dr : BS nR := fun _ => false
  obtain dS : BS nS := fun _ => false
  -- the Markov chains of the three worlds
  have hM1 : Markov P A Cw1 B := fun z => indep_fib_right hP (fun b => (fy1 b, fy1' b)) z hI
  have hM2 : Markov P B Cw2 A := fun z =>
    indep_symm (indep_fib_left hP (fun a => (fx1 a, fx1' a)) z hI)
  have hM0 : Markov P A C0 B :=
    markov_congr (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ => rfl) (fun _ => rfl)
      (markov_addA hP hM1 (side_self A Cw1 (fun a => (fx1 a, fx1' a))))
  -- sides
  have sZc1 : Side A Cw1 Zc := ⟨fun a c => pc (zf (fx1 a) c.1), fun _ => rfl⟩
  have sZc1' : Side A Cw1 Zc' := ⟨fun a c => pc (zf (fx1' a) c.2), fun _ => rfl⟩
  have sZs1 : Side A Cw1 Zs := ⟨fun a c => ps (zf (fx1 a) c.1), fun _ => rfl⟩
  have sZs1' : Side A Cw1 Zs' := ⟨fun a c => ps (zf (fx1' a) c.2), fun _ => rfl⟩
  have sZc2 : Side B Cw2 Zc := ⟨fun b c => pc (zf c.1 (fy1 b)), fun _ => rfl⟩
  have sZc2' : Side B Cw2 Zc' := ⟨fun b c => pc (zf c.2 (fy1' b)), fun _ => rfl⟩
  have sZs2 : Side B Cw2 Zs := ⟨fun b c => ps (zf c.1 (fy1 b)), fun _ => rfl⟩
  have sZs2' : Side B Cw2 Zs' := ⟨fun b c => ps (zf c.2 (fy1' b)), fun _ => rfl⟩
  have sZc0 : Det C0 Zc := ⟨fun p => pc (zf p.1.1 p.2.1), fun _ => rfl⟩
  have sZc0' : Det C0 Zc' := ⟨fun p => pc (zf p.1.2 p.2.2), fun _ => rfl⟩
  have sZs0 : Det C0 Zs := ⟨fun p => ps (zf p.1.1 p.2.1), fun _ => rfl⟩
  have sZs0' : Det C0 Zs' := ⟨fun p => ps (zf p.1.2 p.2.2), fun _ => rfl⟩
  have sY2 : ∀ {ζ : Type} (C : Ω → ζ), Side B C Y2 := fun C => side_self B C fy2
  have sY2' : ∀ {ζ : Type} (C : Ω → ζ), Side B C Y2' := fun C => side_self B C fy2'
  have sX2 : ∀ {ζ : Type} (C : Ω → ζ), Side A C X2 := fun C => side_self A C fx2
  have sX2' : ∀ {ζ : Type} (C : Ω → ζ), Side A C X2' := fun C => side_self A C fx2'
  -- the inner product parts
  have hZc1 : dev P Zc Cw1 ≤ DZ := (dev_out_le P Z Cw1 pc hpc).trans hZ1
  have hZs1 : dev P Zs Cw1 ≤ DZ := (dev_out_le P Z Cw1 ps hps).trans hZ1
  have hZc2 : dev P Zc Cw2 ≤ DZ := (dev_out_le P Z Cw2 pc hpc).trans hZ2
  have hZs2 : dev P Zs Cw2 ≤ DZ := (dev_out_le P Z Cw2 ps hps).trans hZ2
  have hcR : (Fintype.card (BS nR) : ℝ) ≤ 2 ^ (nR : ℝ) := (card_BS nR).le
  have hcS : (Fintype.card (BS nS) : ℝ) ≤ 2 ^ (nS : ℝ) := (card_BS nS).le
  -- world 1: the R-chain
  have chR := chain_spec hP hM1 sZc1 sZc1' (sY2 _) (sY2' _) hslR he hHR hBHR hcZc hcσR hcR hmσR
    (Nat.cast_nonneg _) hZc1 h2DZ hY2 (J := 2 * ℓ) (Nr := 2 * ℓ + 1) le_rfl dr hkHR hkBR
  have hRc : ∀ k ≤ 2 * ℓ, dev P (rs k) (fun ω => (C0 ω, maskR (2 * ℓ + 1) rs rs' dr k ω)) ≤
      (4 * ℓ + 1) * c + 3 * DZ := by
    intro k hk
    have h := chR k hk Cw2 (side_self A Cw1 (fun a => (fx1 a, fx1' a)))
    have hk' : (k : ℝ) ≤ 2 * ℓ := by exact_mod_cast hk
    refine le_trans (dev_le_of_ae (fun p : ((νY1 × νY1) × (νX1 × νX1)) ×
      (Fin (2 * ℓ + 1) → BS nR × BS nR) => ((p.1.2, p.1.1), p.2)) fun _ _ => rfl) (h.trans ?_)
    nlinarith
  -- world 2: the S-chain
  have sRsB : ∀ k, Side B Cw2 (rs k) ∧ Side B Cw2 (rs' k) := fun k =>
    ⟨(chain_side sZc2 (sY2 _) k).2, (chain_side sZc2' (sY2' _) k).2⟩
  have chS := chain_spec hP hM2 sZc2 sZc2' (sX2 _) (sX2' _) hslS he hHS hBHS hcZc hcσS hcS hmσS
    (Nat.cast_nonneg _) hZc2 h2DZ hX2 (J := ℓ) (Nr := ℓ + 1) le_rfl dS hkHS hkBS
  have hSc : ∀ k < ℓ, dev P (ss (k + 1)) (fun ω => ((C0 ω, maskR (2 * ℓ + 1) rs rs' dr (2 * k + 3) ω),
      maskR (ℓ + 1) ss ss' dS (k + 1) ω)) ≤ (4 * ℓ + 1) * c + 3 * DZ := by
    intro k hk
    have hF : Side B Cw2 (fun ω => (Cw1 ω, maskR (2 * ℓ + 1) rs rs' dr (2 * k + 3) ω)) :=
      Side.app2 Prod.mk (side_self B Cw2 (fun b => (fy1 b, fy1' b)))
        (side_maskR dr (fun k => (sRsB k).1) (fun k => (sRsB k).2) _)
    have h := chS (k + 1) (by omega) _ hF
    have hk' : (k : ℝ) + 1 ≤ ℓ := by exact_mod_cast hk
    refine le_trans (dev_le_of_ae (fun p : ((νX1 × νX1) × ((νY1 × νY1) ×
      (Fin (2 * ℓ + 1) → BS nR × BS nR))) × (Fin (ℓ + 1) → BS nS × BS nS) =>
        (((p.1.1, p.1.2.1), p.1.2.2), p.2)) fun _ _ => rfl) (h.trans ?_)
    push_cast; nlinarith
  have hS0 : dev P (ss 0) C0 ≤ c + 3 * DZ := by
    have h := chS 0 (Nat.zero_le _) Cw1 (side_self B Cw2 (fun b => (fy1 b, fy1' b)))
    refine le_trans (dev_le_of_ae (fun p : ((νX1 × νX1) × (νY1 × νY1)) ×
      (Fin (ℓ + 1) → BS nS × BS nS) => p.1) fun _ _ => rfl) (h.trans ?_)
    simp [hc]
  have hR0 : dev P (rs 0) C0 ≤ c + 3 * DZ := by
    have h := chR 0 (Nat.zero_le _) Cw2 (side_self A Cw1 (fun a => (fx1 a, fx1' a)))
    refine le_trans (dev_le_of_ae (fun p : ((νY1 × νY1) × (νX1 × νX1)) ×
      (Fin (2 * ℓ + 1) → BS nR × BS nR) => (p.1.2, p.1.1)) fun _ _ => rfl) (h.trans ?_)
    simp [hc]
  -- the long sources
  set Rsh : Ω → νRs := fun ω => HsR (Y2 ω) (Zs ω) with hRsh
  set Rsh' : Ω → νRs := fun ω => HsR (Y2' ω) (Zs' ω) with hRsh'
  set Ssh : Ω → νSs := fun ω => HsS (X2 ω) (Zs ω) with hSsh
  set Ssh' : Ω → νSs := fun ω => HsS (X2' ω) (Zs' ω) with hSsh'
  have hRshd : dev P Rsh C0 ≤ c + DZ := by
    have key := round1 hP (markov_symm hM1) (sY2 Cw1) sZs1
      (Side.app2 Prod.mk (Side.app2 Prod.mk sZs1 sZs1') (side_self A Cw1 (fun a => (fx1 a, fx1' a))))
      he hHsR hZs1 (condMinEnt_mono hkRs hP hY2)
    exact le_trans (dev_le_of_ae (fun p : (νY1 × νY1) × ((νZs × νZs) × (νX1 × νX1)) =>
      (p.2.2, p.1)) fun _ _ => rfl) key
  have hSshd : dev P Ssh C0 ≤ c + DZ := by
    have key := round1 hP (markov_symm hM2) (sX2 Cw2) sZs2
      (Side.app2 Prod.mk (Side.app2 Prod.mk sZs2 sZs2') (side_self B Cw2 (fun b => (fy1 b, fy1' b))))
      he hHsS hZs2 (condMinEnt_mono hkSs hP hX2)
    exact le_trans (dev_le_of_ae (fun p : (νX1 × νX1) × ((νZs × νZs) × (νY1 × νY1)) =>
      (p.1, p.2.2)) fun _ _ => rfl) key
  -- world 0: sides
  have sRs0 : ∀ k, Side B C0 (rs k) := fun k => (chain_side (sZc0.side B) (sY2 C0) k).2
  have sRs0' : ∀ k, Side B C0 (rs' k) := fun k => (chain_side (sZc0'.side B) (sY2' C0) k).2
  have sSs0 : ∀ k, Side A C0 (ss k) := fun k => (chain_side (sZc0.side A) (sX2 C0) k).2
  have sSs0' : ∀ k, Side A C0 (ss' k) := fun k => (chain_side (sZc0'.side A) (sX2' C0) k).2
  -- level 0
  set δ0 := c + 3 * DZ with hδ0
  have h2δ0 : 2 * δ0 ≤ mass P := by
    have : (0 : ℝ) ≤ 2 ^ (-(u : ℝ)) := by positivity
    nlinarith [mass_nonneg hP]
  set V0 : ℕ → Ω → BS (aL 0) := fun i ω => acbBits 1 1 u (aL 0) nS nR (ss 0 ω) (rs 0 ω)
    (bit1 (adv i)) with hV0d
  set V0' : ℕ → Ω → BS (aL 0) := fun i ω => acbBits 1 1 u (aL 0) nS nR (ss' 0 ω) (rs' 0 ω)
    (bit1 (adv' i)) with hV0d'
  set E0 := 9 ^ 1 * (4 * (2 : ℝ) ^ (-(u : ℝ)) * mass P + 3 * (δ0 + δ0)) + δ0 with hE0
  have m1 : ∀ ω, maskR (2 * ℓ + 1) rs rs' dr 1 ω =
      (fun q : BS nR × BS nR => fun i : Fin (2 * ℓ + 1) => if i.val < 1 then q else (dr, dr))
        (rs 0 ω, rs' 0 ω) := by
    intro ω; funext i
    show (if i.val < 1 then (rs i ω, rs' i ω) else (dr, dr)) =
      (if i.val < 1 then (rs 0 ω, rs' 0 ω) else (dr, dr))
    by_cases hi : i.val < 1
    · rw [if_pos hi, if_pos hi, show i.val = 0 by omega]
    · rw [if_neg hi, if_neg hi]
  have hV0 : ∀ i, dev P (V0 i) (fun ω => (C0 ω, maskR (2 * ℓ + 1) rs rs' dr 1 ω)) ≤ E0 := by
    intro i
    have key := level0_spec u (aL 0) nS nR hP hM0 (sSs0 0) (sSs0' 0) (sRs0 0) (sRs0' 0)
      (b := adv i) (b' := !adv i) (by cases adv i <;> simp) hS0 hR0 h2δ0 hlogX hlogY hX0n hY0n
      hkx0 hny hsm0
    refine le_trans (dev_le_of_ae (fun p : (((νX1 × νX1) × (νY1 × νY1)) × (BS nR × BS nR)) ×
      BS (aL 0) => (p.1.1, fun i : Fin (2 * ℓ + 1) => if i.val < 1 then p.1.2 else (dr, dr)))
      fun ω _ => ?_) key
    rw [m1]
  have hV0g : dev P (V0 h0) (fun ω => ((C0 ω, maskR (2 * ℓ + 1) rs rs' dr 1 ω), V0' h0 ω)) ≤
      E0 := by
    have key := level0_spec u (aL 0) nS nR hP hM0 (sSs0 0) (sSs0' 0) (sRs0 0) (sRs0' 0)
      hadv hS0 hR0 h2δ0 hlogX hlogY hX0n hY0n hkx0 hny hsm0
    refine le_trans (dev_le_of_ae (fun p : (((νX1 × νX1) × (νY1 × νY1)) × (BS nR × BS nR)) ×
      BS (aL 0) => ((p.1.1, fun i : Fin (2 * ℓ + 1) => if i.val < 1 then p.1.2 else (dr, dr)),
        p.2)) fun ω _ => ?_) key
    rw [m1]
  have hV0s : ∀ i, Side (maskR (ℓ + 1) ss ss' dS 1)
      (fun ω => (C0 ω, maskR (2 * ℓ + 1) rs rs' dr 1 ω)) (V0 i) := by
    intro i
    refine ⟨fun pa c => acbBits 1 1 u (aL 0) nS nR (pa ⟨0, by omega⟩).1 (c.2 ⟨0, by omega⟩).1
      (bit1 (adv i)), fun ω => ?_⟩
    show acbBits 1 1 u (aL 0) nS nR (ss 0 ω) (rs 0 ω) (bit1 (adv i)) = acbBits 1 1 u (aL 0) nS nR
      (maskR (ℓ + 1) ss ss' dS 1 ω ⟨0, by omega⟩).1
      (maskR (2 * ℓ + 1) rs rs' dr 1 ω ⟨0, by omega⟩).1 (bit1 (adv i))
    rw [maskR_apply (by omega), maskR_apply (by omega)]
  have hV0s' : ∀ i, Side (maskR (ℓ + 1) ss ss' dS 1)
      (fun ω => (C0 ω, maskR (2 * ℓ + 1) rs rs' dr 1 ω)) (V0' i) := by
    intro i
    refine ⟨fun pa c => acbBits 1 1 u (aL 0) nS nR (pa ⟨0, by omega⟩).2 (c.2 ⟨0, by omega⟩).2
      (bit1 (adv' i)), fun ω => ?_⟩
    show acbBits 1 1 u (aL 0) nS nR (ss' 0 ω) (rs' 0 ω) (bit1 (adv' i)) =
      acbBits 1 1 u (aL 0) nS nR (maskR (ℓ + 1) ss ss' dS 1 ω ⟨0, by omega⟩).2
      (maskR (2 * ℓ + 1) rs rs' dr 1 ω ⟨0, by omega⟩).2 (bit1 (adv' i))
    rw [maskR_apply (by omega), maskR_apply (by omega)]
  -- the tree
  have hTree := tree_spec hP hM0 hsl he hEw hEq hEr hEs (card_BS (aL 0)) (card_BS nR)
    (card_BS nS) hcσ1 hcN hcO hcT hkw hkq hkr hks (le_refl (2 * ℓ + 1)) (le_refl (ℓ + 1)) dr dS
    sRs0 sRs0' sSs0 sSs0' hRc hSc hV0s hV0s' hV0 hh0 hV0g hsmT
  -- the caps of `R♯` and `S♯` at `C₀`
  set W := rows sl Ew Eq Er Es V0 rs ss ℓ 0 with hWd
  set W' := rows sl Ew Eq Er Es V0' rs' ss' ℓ 0 with hWd'
  set Cm : Ω → ((νX1 × νX1) × (νY1 × νY1)) × (Fin (2 * ℓ + 1) → BS nR × BS nR) :=
    fun ω => (C0 ω, maskR (2 * ℓ + 1) rs rs' dr (2 * ℓ + 1) ω) with hCm
  have sRsh : Side B C0 Rsh := ⟨fun b p => HsR (fy2 b) (ps (zf p.1.1 p.2.1)), fun _ => rfl⟩
  have sRsh' : Side B C0 Rsh' := ⟨fun b p => HsR (fy2' b) (ps (zf p.1.2 p.2.2)), fun _ => rfl⟩
  have sSsh : Side A C0 Ssh := ⟨fun a p => HsS (fx2 a) (ps (zf p.1.1 p.2.1)), fun _ => rfl⟩
  have sSsh' : Side A C0 Ssh' := ⟨fun a p => HsS (fx2' a) (ps (zf p.1.2 p.2.2)), fun _ => rfl⟩
  have hcd0 : 0 ≤ c + DZ := by linarith
  obtain ⟨gR, hgR⟩ := sRsh
  obtain ⟨w1, hw1, hloss1, hMw1, hent1⟩ := exists_cap hP hM0 gR hgR hRshd (by linarith)
  set P1 : Ω → ℝ := fun ω => P ω * w1 (B ω) (C0 ω) with hP1
  have h01 : ∀ ω, 0 ≤ P1 ω := fun ω => mul_nonneg (hP ω) (hw1 _ _).1
  have h11 : ∀ ω, P1 ω ≤ P ω := fun ω => mul_le_of_le_one_right (hP ω) (hw1 _ _).2
  have hSshd1 : dev P1 Ssh C0 ≤ (c + DZ) + (c + DZ) := by
    have := dev_le_weights h11 Ssh C0; linarith
  obtain ⟨gS, hgS⟩ := sSsh
  obtain ⟨w2, hw2, hloss2, hMw2, hent2⟩ := exists_cap h01 (markov_symm hMw1) gS hgS hSshd1
    (by linarith)
  set P2 : Ω → ℝ := fun ω => P1 ω * w2 (A ω) (C0 ω) with hP2
  have h02 : ∀ ω, 0 ≤ P2 ω := fun ω => mul_nonneg (h01 ω) (hw2 _ _).1
  have h12 : ∀ ω, P2 ω ≤ P1 ω := fun ω => mul_le_of_le_one_right (h01 ω) (hw2 _ _).2
  have h2P : ∀ ω, P2 ω ≤ P ω := fun ω => (h12 ω).trans (h11 ω)
  have hMP2 : Markov P2 A C0 B := markov_symm hMw2
  have hm1 : mass P - mass P1 ≤ c + DZ := hloss1
  have hm2 : mass P1 - mass P2 ≤ (c + DZ) + (c + DZ) := hloss2
  have hlossT : mass P - mass P2 ≤ 3 * (c + DZ) := by linarith
  have hRe2 : CondMinEnt P2 Rsh C0 (nRs - 2 - 1) := by
    have hlog : Real.logb 2 (Fintype.card νRs) = nRs := by
      rw [hcRs, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hlog] at hent1
    exact condMinEnt_le_weights h02 h12 (by linarith) hent1
  have hSe2 : CondMinEnt P2 Ssh C0 (nSs - 2) := by
    have hlog : Real.logb 2 (Fintype.card νSs) = nSs := by
      rw [hcSs, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hlog] at hent2; exact hent2
  have sRsh : Side B C0 Rsh := ⟨gR, hgR⟩
  have sSsh : Side A C0 Ssh := ⟨gS, hgS⟩
  -- the start of the growth
  have dCmC0 : Det Cm C0 := ⟨fun p => p.1, fun _ => rfl⟩
  have sMask : Side B C0 (maskR (2 * ℓ + 1) rs rs' dr (2 * ℓ + 1)) :=
    side_maskR dr sRs0 sRs0' _
  have hMCm : Markov P2 A Cm B := markov_addB h02 hMP2 sMask
  have dRk : ∀ k ≤ 2 * ℓ, Det Cm (rs k) ∧ Det Cm (rs' k) := by
    intro k hk
    refine ⟨⟨fun p => (p.2 ⟨k, by omega⟩).1, fun ω => ?_⟩, ⟨fun p => (p.2 ⟨k, by omega⟩).2,
      fun ω => ?_⟩⟩
    · show rs k ω = (maskR (2 * ℓ + 1) rs rs' dr (2 * ℓ + 1) ω ⟨k, by omega⟩).1
      rw [maskR_apply (by omega)]
    · show rs' k ω = (maskR (2 * ℓ + 1) rs rs' dr (2 * ℓ + 1) ω ⟨k, by omega⟩).2
      rw [maskR_apply (by omega)]
  have sW : Side A Cm W := rows_side (fun i => Side.app2
      (fun a b => acbBits 1 1 u (aL 0) nS nR a b (bit1 (adv i))) ((sSs0 0).refine dCmC0)
      ((dRk 0 (by omega)).1.side A)) ℓ (fun k hk => (dRk k hk).1.side A)
      (fun k _ => (sSs0 k).refine dCmC0) 0
  have sW' : Side A Cm W' := rows_side (fun i => Side.app2
      (fun a b => acbBits 1 1 u (aL 0) nS nR a b (bit1 (adv' i))) ((sSs0' 0).refine dCmC0)
      ((dRk 0 (by omega)).2.side A)) ℓ (fun k hk => (dRk k hk).2.side A)
      (fun k _ => (sSs0' k).refine dCmC0) 0
  have dCi : Det (fun ω => (Cm ω, W' ω)) C0 := ⟨fun p => p.1.1, fun _ => rfl⟩
  have hG : GInv P2 A B Ssh Ssh' Rsh Rsh' W W' (treeErr E0 (4 * (e + 2 ^ (-s)) * mass P)
      ((4 * ℓ + 1) * c + 3 * DZ) ℓ + 3 * (c + DZ)) (nSs - 2 - aL 0)
      (nRs - 3 - 2 * ((2 * ℓ + 1 : ℕ) : ℝ) * nR) := by
    refine ⟨_, inferInstance, inferInstance, fun ω => (Cm ω, W' ω), markov_addA h02 hMCm sW',
      sSsh.refine dCi, sSsh'.refine dCi, sRsh.refine dCi, sRsh'.refine dCi,
      sW.refine ⟨fun p => p.1, fun _ => rfl⟩, ⟨fun p => p.2, fun _ => rfl⟩, ?_, ?_, ?_⟩
    · have := dev_le_weights h2P W (fun ω => (Cm ω, W' ω)); linarith
    · have h1 : CondMinEnt P2 Ssh Cm (nSs - 2) := cme_other h02 hMP2 sSsh sMask hSe2
      exact condMinEnt_pair h02 W' (card_BS (aL 0)).le h1
    · have h1 := condMinEnt_pair h02 (maskR (2 * ℓ + 1) rs rs' dr (2 * ℓ + 1))
        (card_maskT_le (N := 2 * ℓ + 1) hcR) hRe2
      have h2 : CondMinEnt P2 Rsh Cm (nRs - 3 - 2 * ((2 * ℓ + 1 : ℕ) : ℝ) * nR) :=
        condMinEnt_mono (le_of_eq (by ring)) h02 h1
      exact cme_other h02 (markov_symm hMCm) (sRsh.refine dCmC0) sW' h2
  -- the growth
  have hGr := grow_spec (fun j => BS (aL j)) (fun j => BS (bL j)) h02 he hER hES
    (fun j => (card_BS (aL j)).le) (fun j => (card_BS (bL j)).le) J hkR hkS hG
  set G := grow (fun j => BS (aL j)) (fun j => BS (bL j)) ER ES W Rsh Ssh (J + 1) with hGd
  set G' := grow (fun j => BS (aL j)) (fun j => BS (bL j)) ER ES W' Rsh' Ssh' (J + 1) with hGd'
  have a1 : dev P2 (fun ω => pre (G ω)) (fun ω => (pre (G' ω), B ω)) ≤
      dev P2 G (fun ω => (pre (G' ω), B ω)) := dev_out_le P2 G _ pre hpre
  have a2 : dev P2 G (fun ω => (pre (G' ω), B ω)) ≤ dev P2 G (fun ω => (G' ω, B ω)) :=
    dev_le_of_ae (fun p : BS (aL (J + 1)) × β => (pre p.1, p.2)) fun _ _ => rfl
  have back := dev_le_weights' h2P (fun ω => pre (G ω)) (fun ω => (pre (G' ω), B ω))
  have hmass2 : mass P2 ≤ mass P := sum_le_sum fun ω _ => h2P ω
  have hcm : (e + 2 ^ (-s)) * mass P2 ≤ c :=
    mul_le_mul_of_nonneg_left hmass2 (by positivity)
  have hJ : (0 : ℝ) ≤ 2 * J + 2 := by positivity
  show dev P (fun ω => pre (G ω)) (fun ω => (pre (G' ω), B ω)) ≤ _
  nlinarith

end Prob
