/-
# One merge level of [Li17, Step 3] (Claim 5.5), the good row

Two rows `V₁, V₂` of level `j` (functions of the past `PA` of the `x`-side and of the
conditioning `C`), the look-ahead outputs `R₁ = r_{2j+1}`, `R₂ = r_{2j+2}` (`y`-side) and
`S = s_{j+1}` (`x`-side) give the row of level `j + 1`

  `V̂ = E_s(S, E_r(R₂, E_q(V₂, E_w(R₁, slice(V₁)))))`

(the NIPM of [Li17, Section 4] with `L = 2`, then `Ext(R_{2j+2}, ·)` and `Ext'(S_{j+1}, ·)`).
If one of the two rows is close to uniform given its tampered copy (and the other row is close to
uniform), then `V̂` is close to uniform given its tampered copy and `(C, R₁, R₁', R₂, R₂')`.

`merge_good1`: the good row is `V₁` (case `h = 1` of [Li17, Theorem 4.2]); `merge_good2`: it is
`V₂` (case `h = 2`). The proof follows [Li17, proof of Claim 5.5]: five rounds (slice, NIPM
extraction from `R₁`, NIPM extraction from `V₂`, `Ext(R₂, ·)`, `Ext'(S, ·)`), each fixing the
tampered output on the source's side before and the seed after; a source only known to be close to
uniform is capped first (`cround`, or `exists_cap` for `V₂`).
-/
import Pseudorandom.Li17.Tools

open Finset

namespace Prob

section SideTrans

variable {Ω α ζ π γ : Type*}

lemma Side.trans {A : Ω → α} {C : Ω → ζ} {W : Ω → π} {V : Ω → γ} (hW : Side A C W)
    (hV : Side W C V) : Side A C V := by
  obtain ⟨g, hg⟩ := hW; obtain ⟨h, hh⟩ := hV
  exact ⟨fun a c => h (g a c) c, fun ω => by rw [hh, hg]⟩

end SideTrans

variable {Ω α β ζ π νV σ1 ρN νO νT νR νS : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype ζ] [DecidableEq ζ] [Fintype π] [DecidableEq π]
  [Fintype νV] [DecidableEq νV] [Fintype σ1] [DecidableEq σ1] [Fintype ρN] [DecidableEq ρN]
  [Fintype νO] [DecidableEq νO] [Fintype νT] [DecidableEq νT] [Fintype νR] [DecidableEq νR]
  [Fintype νS] [DecidableEq νS] [Nonempty νV] [Nonempty σ1] [Nonempty ρN] [Nonempty νO]
  [Nonempty νT] [Nonempty νR] [Nonempty νS]

/-- The merged row. -/
def mergeRow (sl : νV → σ1) (Ew : νR → σ1 → ρN) (Eq : νV → ρN → νO) (Er : νR → νO → νT)
    (Es : νS → νT → νV) (v1 v2 : νV) (r1 r2 : νR) (s : νS) : νV :=
  Es s (Er r2 (Eq v2 (Ew r1 (sl v1))))

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **Merge, good row first** ([Li17, Claim 5.5] with [Li17, Theorem 4.2], case `h = 1`). -/
theorem merge_good1 {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β} {C : Ω → ζ}
    (hM : Markov P A C B) {sl : νV → σ1}
    (hsl : ∀ r', ((univ.filter fun v => sl v = r').card : ℝ) * Fintype.card σ1 = Fintype.card νV)
    {Ew : νR → σ1 → ρN} {Eq : νV → ρN → νO} {Er : νR → νO → νT} {Es : νS → νT → νV}
    {PA : Ω → π} (hPA : Side A C PA) {V1 V2 V1' V2' : Ω → νV} (hV1 : Side PA C V1)
    (hV2 : Side PA C V2) (hV1' : Side PA C V1') (hV2' : Side PA C V2')
    {R1 R1' R2 R2' : Ω → νR} (hR1s : Side B C R1) (hR1s' : Side B C R1') (hR2s : Side B C R2)
    (hR2s' : Side B C R2') {S S' : Ω → νS} (hSs : Side A C S) (hSs' : Side A C S')
    {e s ε δ nV nR nS mσ mN mO mT kw kq kr ks : ℝ} (he : 0 ≤ e)
    (hEw : IsSExt Ew kw e) (hEq : IsSExt Eq kq e) (hEr : IsSExt Er kr e) (hEs : IsSExt Es ks e)
    (hcV : (Fintype.card νV : ℝ) = 2 ^ nV) (hcR : (Fintype.card νR : ℝ) = 2 ^ nR)
    (hcS : (Fintype.card νS : ℝ) = 2 ^ nS) (hcσ : (Fintype.card σ1 : ℝ) ≤ 2 ^ mσ)
    (hcN : (Fintype.card ρN : ℝ) ≤ 2 ^ mN) (hcO : (Fintype.card νO : ℝ) ≤ 2 ^ mO)
    (hcT : (Fintype.card νT : ℝ) ≤ 2 ^ mT)
    (hkw : kw + s ≤ nR - 2 - mN) (hkq : kq + s ≤ nV - 2 - 2 * mσ - mO)
    (hkr : kr + s ≤ nR - 2 - mT) (hks : ks + s ≤ nS - 2 - nV)
    (hgood : dev P V1 (fun ω => (C ω, V1' ω)) ≤ ε) (hdV2 : dev P V2 C ≤ ε)
    (hR1 : dev P R1 C ≤ δ) (hR2 : dev P R2 (fun ω => (C ω, (R1 ω, R1' ω))) ≤ δ)
    (hS : dev P S (fun ω => ((C ω, ((R1 ω, R1' ω), (R2 ω, R2' ω))), PA ω)) ≤ δ)
    (hsmall : 4 * ε + 4 * δ ≤ mass P) :
    dev P (fun ω => mergeRow sl Ew Eq Er Es (V1 ω) (V2 ω) (R1 ω) (R2 ω) (S ω))
      (fun ω => ((C ω, ((R1 ω, R1' ω), (R2 ω, R2' ω))),
        mergeRow sl Ew Eq Er Es (V1' ω) (V2' ω) (R1' ω) (R2' ω) (S' ω))) ≤
      4 * (e + 2 ^ (-s)) * mass P + 9 * ε + 6 * δ := by
  have hε0 : 0 ≤ ε := (dev_nonneg _ _ _).trans hgood
  have hδ0 : 0 ≤ δ := (dev_nonneg _ _ _).trans hR1
  -- sides
  have hV1A := hPA.trans hV1
  have hV2A := hPA.trans hV2
  have hV1A' := hPA.trans hV1'
  have hV2A' := hPA.trans hV2'
  -- cap `V₂` at `C`
  obtain ⟨gV2, hgV2⟩ := hV2A
  obtain ⟨w, hw, hloss, hMw, hent⟩ := exists_cap hP (markov_symm hM) gV2 hgV2 hdV2 (by linarith)
  set P2 : Ω → ℝ := fun ω => P ω * w (A ω) (C ω) with hP2
  have h0 : ∀ ω, 0 ≤ P2 ω := fun ω => mul_nonneg (hP ω) (hw _ _).1
  have h1 : ∀ ω, P2 ω ≤ P ω := fun ω => mul_le_of_le_one_right (hP ω) (hw _ _).2
  have hmass2 : mass P2 ≤ mass P := sum_le_sum fun ω _ => h1 ω
  have hM2 : Markov P2 A C B := markov_symm hMw
  have hlogV : Real.logb 2 (Fintype.card νV) = nV := by
    rw [hcV, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlogV] at hent
  have hV2A : Side A C V2 := ⟨gV2, hgV2⟩
  -- the variables
  set S1 : Ω → σ1 := fun ω => sl (V1 ω) with hS1d
  set S1' : Ω → σ1 := fun ω => sl (V1' ω) with hS1d'
  set Rn : Ω → ρN := fun ω => Ew (R1 ω) (S1 ω) with hRnd
  set Rn' : Ω → ρN := fun ω => Ew (R1' ω) (S1' ω) with hRnd'
  set out : Ω → νO := fun ω => Eq (V2 ω) (Rn ω) with houtd
  set out' : Ω → νO := fun ω => Eq (V2' ω) (Rn' ω) with houtd'
  set Vt : Ω → νT := fun ω => Er (R2 ω) (out ω) with hVtd
  set Vt' : Ω → νT := fun ω => Er (R2' ω) (out' ω) with hVtd'
  set C1 : Ω → ζ × σ1 := fun ω => (C ω, S1' ω) with hC1
  set C2 : Ω → ((ζ × σ1) × ρN) × σ1 := fun ω => ((C1 ω, Rn' ω), S1 ω) with hC2
  -- determined variables
  have dC1C : Det C1 C := ⟨fun p => p.1, fun _ => rfl⟩
  have dC1S1' : Det C1 S1' := ⟨fun p => p.2, fun _ => rfl⟩
  have dC2C1 : Det C2 C1 := ⟨fun p => p.1.1, fun _ => rfl⟩
  have dC2Rn' : Det C2 Rn' := ⟨fun p => p.1.2, fun _ => rfl⟩
  have dC2S1 : Det C2 S1 := ⟨fun p => p.2, fun _ => rfl⟩
  have dC2C : Det C2 C := Det.refine dC2C1 dC1C
  -- sides at `C`
  have sS1 : Side A C S1 := hV1A.map sl
  have sS1' : Side A C S1' := hV1A'.map sl
  have hloss2 : mass P - mass P2 ≤ ε := hloss
  have hM2 : Markov P2 A C B := hM2
  -- Step 2: `Rn = E_w(R₁, S₁)`, conditioning `C₁ = (C, S₁')`, fix `Rn'` then `S₁`
  have hMC1 : Markov P2 A C1 B := markov_addA h0 hM2 sS1'
  have step2 : dev P2 Rn C2 ≤ (e + 2 ^ (-s)) * mass P2 + 2 * ε + 2 * (δ + ε) := by
    have hD : dev P2 S1 C1 ≤ 2 * ε := by
      have a1 := dev_le_weights h1 S1 C1
      have a2 : dev P S1 C1 ≤ dev P V1 C1 := dev_out_le P V1 C1 sl hsl
      have a3 : dev P V1 C1 ≤ dev P V1 (fun ω => (C ω, V1' ω)) :=
        dev_le_of_ae (fun p : ζ × νV => (p.1, sl p.2)) fun _ _ => rfl
      linarith
    have hXd : dev P2 R1 C1 ≤ δ + ε := by
      rw [show dev P2 R1 C1 = dev P2 R1 C from dev_add_other h0 hM2 hR1s sS1']
      have := dev_le_weights h1 R1 C; linarith
    have hR1C1 : Side B C1 R1 := hR1s.refine dC1C
    have hS1C1 : Side A C1 S1 := sS1.refine dC1C
    have hRn'C1 : Side B C1 Rn' := (hR1s'.refine dC1C).app2 Ew (dC1S1'.side B)
    have := cround h0 (markov_symm hMC1) hR1C1 hS1C1 hRn'C1 hS1C1 he hEw hD hXd hcR hcN hkw
      (by linarith)
    exact this
  -- Step 3: `out = E_q(V₂, Rn)` at `C₂`, fix `out'` then `(Rn, R₁, R₁')`
  have hMC1' : Markov P2 A (fun ω => (C1 ω, Rn' ω)) B :=
    markov_addB h0 hMC1 ((hR1s'.refine dC1C).app2 Ew (dC1S1'.side B))
  have hMC2 : Markov P2 A C2 B :=
    markov_addA h0 hMC1' (sS1.refine (Det.refine (⟨fun p => p.1, fun _ => rfl⟩ :
      Det (fun ω => (C1 ω, Rn' ω)) C1) dC1C))
  set G3 : Ω → ρN × (νR × νR) := fun ω => (Rn ω, (R1 ω, R1' ω)) with hG3
  set C3 : Ω → (((((ζ × σ1) × ρN) × σ1) × νO) × (ρN × (νR × νR))) :=
    fun ω => ((C2 ω, out' ω), G3 ω) with hC3
  have hRnC2 : Side B C2 Rn := (hR1s.refine dC2C).app2 Ew (dC2S1.side B)
  have hout'C2 : Side A C2 out' := (hV2A'.refine dC2C).app2 Eq (dC2Rn'.side A)
  have hG3C2 : Side B C2 G3 :=
    hRnC2.app2 Prod.mk ((hR1s.refine dC2C).app2 Prod.mk (hR1s'.refine dC2C))
  have hH3 : CondMinEnt P2 V2 (fun ω => (C2 ω, out' ω)) (kq + s) := by
    have e1 : CondMinEnt P2 V2 C1 (nV - 2 - mσ) := condMinEnt_pair h0 S1' hcσ hent
    have e2 : CondMinEnt P2 V2 (fun ω => (C1 ω, Rn' ω)) (nV - 2 - mσ) :=
      cme_other h0 hMC1 (hV2A.refine dC1C) ((hR1s'.refine dC1C).app2 Ew (dC1S1'.side B)) e1
    have e3 : CondMinEnt P2 V2 C2 (nV - 2 - mσ - mσ) := condMinEnt_pair h0 S1 hcσ e2
    have e4 : CondMinEnt P2 V2 (fun ω => (C2 ω, out' ω)) (nV - 2 - mσ - mσ - mO) :=
      condMinEnt_pair h0 out' hcO e3
    exact condMinEnt_mono (by linarith) h0 e4
  have step3 : dev P2 out C3 ≤ (e + 2 ^ (-s)) * mass P2 +
      ((e + 2 ^ (-s)) * mass P2 + 2 * ε + 2 * (δ + ε)) :=
    round h0 hMC2 (hV2A.refine dC2C) hRnC2 hout'C2 hG3C2 he hEq step2 hH3
  -- Step 4: `Vt = E_r(R₂, out)` at `C₃`, fix `Vt'` then `out`
  have hMC2' : Markov P2 A (fun ω => (C2 ω, out' ω)) B := markov_addA h0 hMC2 hout'C2
  have dC3a : Det C3 (fun ω => (C2 ω, out' ω)) := ⟨fun p => p.1, fun _ => rfl⟩
  have dC3C2 : Det C3 C2 := Det.refine dC3a ⟨fun p => p.1, fun _ => rfl⟩
  have hMC3 : Markov P2 A C3 B := markov_addB h0 hMC2' (hG3C2.refine ⟨fun p => p.1, fun _ => rfl⟩)
  have dC3C : Det C3 C := Det.refine dC3C2 dC2C
  have dC3out' : Det C3 out' := Det.refine dC3a ⟨fun p => p.2, fun _ => rfl⟩
  have dC3Rn : Det C3 Rn := ⟨fun p => p.2.1, fun _ => rfl⟩
  have hR2C3 : Side B C3 R2 := hR2s.refine dC3C
  have houtC3 : Side A C3 out := (hV2A.refine dC3C).app2 Eq (dC3Rn.side A)
  have hVt'C3 : Side B C3 Vt' := (hR2s'.refine dC3C).app2 Er (dC3out'.side B)
  have hXd4 : dev P2 R2 C3 ≤ δ + ε := by
    have a1 := dev_le_weights h1 R2 C3
    set W : Ω → (νV × νV) × (νV × νV) := fun ω => ((V1 ω, V1' ω), (V2 ω, V2' ω)) with hW
    have a2 : dev P R2 C3 ≤ dev P R2 (fun ω => ((C ω, (R1 ω, R1' ω)), W ω)) := by
      refine dev_le_of_ae (fun p : (ζ × (νR × νR)) × ((νV × νV) × (νV × νV)) =>
        ((((((p.1.1, sl p.2.1.2), Ew p.1.2.2 (sl p.2.1.2)), sl p.2.1.1),
          Eq p.2.2.2 (Ew p.1.2.2 (sl p.2.1.2))),
          (Ew p.1.2.1 (sl p.2.1.1), (p.1.2.1, p.1.2.2))))) fun _ _ => rfl
    have hMR : Markov P A (fun ω => (C ω, (R1 ω, R1' ω))) B :=
      markov_addB hP hM (hR1s.app2 Prod.mk hR1s')
    have dR : Det (fun ω => (C ω, (R1 ω, R1' ω))) C := ⟨fun p => p.1, fun _ => rfl⟩
    have hWs : Side A (fun ω => (C ω, (R1 ω, R1' ω))) W :=
      ((hV1A.app2 Prod.mk hV1A').app2 Prod.mk (hV2A.app2 Prod.mk hV2A')).refine dR
    have a3 : dev P R2 (fun ω => ((C ω, (R1 ω, R1' ω)), W ω)) =
        dev P R2 (fun ω => (C ω, (R1 ω, R1' ω))) :=
      dev_add_other hP hMR (hR2s.refine dR) hWs
    linarith
  set C4 : Ω → ((((((ζ × σ1) × ρN) × σ1) × νO) × (ρN × (νR × νR))) × νT) × νO :=
    fun ω => ((C3 ω, Vt' ω), out ω) with hC4
  have step4 : dev P2 Vt C4 ≤ (e + 2 ^ (-s)) * mass P2 + ((e + 2 ^ (-s)) * mass P2 +
      ((e + 2 ^ (-s)) * mass P2 + 2 * ε + 2 * (δ + ε))) + 2 * (δ + ε) :=
    cround h0 (markov_symm hMC3) hR2C3 houtC3 hVt'C3 houtC3 he hEr step3 hXd4 hcR hcT hkr
      (by linarith)
  -- Step 5: `V̂ = E_s(S, Vt)` at `C₄`, fix `V̂'` then `(Vt, R₂, R₂')`
  have hMC3' : Markov P2 A (fun ω => (C3 ω, Vt' ω)) B := markov_addB h0 hMC3 hVt'C3
  have dC4a : Det C4 (fun ω => (C3 ω, Vt' ω)) := ⟨fun p => p.1, fun _ => rfl⟩
  have dC4C3 : Det C4 C3 := Det.refine dC4a ⟨fun p => p.1, fun _ => rfl⟩
  have dC4C : Det C4 C := Det.refine dC4C3 dC3C
  have hMC4 : Markov P2 A C4 B :=
    markov_addA h0 hMC3' (houtC3.refine ⟨fun p => p.1, fun _ => rfl⟩)
  have dC4Vt' : Det C4 Vt' := Det.refine dC4a ⟨fun p => p.2, fun _ => rfl⟩
  have dC4out : Det C4 out := ⟨fun p => p.2, fun _ => rfl⟩
  have hSC4 : Side A C4 S := hSs.refine dC4C
  have hVtC4 : Side B C4 Vt := (hR2s.refine dC4C).app2 Er (dC4out.side B)
  have hVh'C4 : Side A C4 (fun ω => Es (S' ω) (Vt' ω)) :=
    (hSs'.refine dC4C).app2 Es (dC4Vt'.side A)
  have hG5C4 : Side B C4 (fun ω => (Vt ω, (R2 ω, R2' ω))) :=
    hVtC4.app2 Prod.mk ((hR2s.refine dC4C).app2 Prod.mk (hR2s'.refine dC4C))
  obtain ⟨g1, hg1⟩ := hV1
  obtain ⟨g2, hg2⟩ := hV2
  obtain ⟨g1', hg1'⟩ := hV1'
  obtain ⟨g2', hg2'⟩ := hV2'
  have hXd5 : dev P2 S C4 ≤ δ + ε := by
    have a1 := dev_le_weights h1 S C4
    have a2 : dev P S C4 ≤
        dev P S (fun ω => ((C ω, ((R1 ω, R1' ω), (R2 ω, R2' ω))), PA ω)) := by
      refine dev_le_of_ae (fun p : (ζ × ((νR × νR) × (νR × νR))) × π =>
        ((((((((p.1.1, sl (g1' p.2 p.1.1)), Ew p.1.2.1.2 (sl (g1' p.2 p.1.1))),
          sl (g1 p.2 p.1.1)), Eq (g2' p.2 p.1.1) (Ew p.1.2.1.2 (sl (g1' p.2 p.1.1)))),
          (Ew p.1.2.1.1 (sl (g1 p.2 p.1.1)), (p.1.2.1.1, p.1.2.1.2))),
          Er p.1.2.2.2 (Eq (g2' p.2 p.1.1) (Ew p.1.2.1.2 (sl (g1' p.2 p.1.1))))),
          Eq (g2 p.2 p.1.1) (Ew p.1.2.1.1 (sl (g1 p.2 p.1.1)))))) fun ω _ => ?_
      simp only [hC4, hC3, hC2, hC1, hG3, hVtd', houtd', houtd, hRnd', hRnd, hS1d', hS1d,
        hg1 ω, hg2 ω, hg1' ω, hg2' ω]
    linarith
  have step5 := cround h0 hMC4 hSC4 hVtC4 hVh'C4 hG5C4 he hEs step4 hXd5 hcS
    (le_of_eq hcV) hks (by linarith)
  -- back to `P`, and to the conditioning of the statement
  set Vh : Ω → νV := fun ω => mergeRow sl Ew Eq Er Es (V1 ω) (V2 ω) (R1 ω) (R2 ω) (S ω)
    with hVhd
  set T : Ω → (ζ × ((νR × νR) × (νR × νR))) × νV := fun ω => ((C ω, ((R1 ω, R1' ω),
    (R2 ω, R2' ω))), mergeRow sl Ew Eq Er Es (V1' ω) (V2' ω) (R1' ω) (R2' ω) (S' ω)) with hTd
  have hfin : dev P2 Vh T ≤ dev P2 (fun ω => Es (S ω) (Vt ω))
      (fun ω => ((C4 ω, Es (S' ω) (Vt' ω)), (Vt ω, (R2 ω, R2' ω)))) := by
    refine dev_le_of_ae (fun p => ((p.1.1.1.1.1.1.1.1.1, ((p.1.1.1.1.2.2.1,
      p.1.1.1.1.2.2.2), (p.2.2.1, p.2.2.2))), p.1.2)) fun ω _ => ?_
    rfl
  have hback := dev_le_weights' h1 Vh T
  have e1 : (e + 2 ^ (-s)) * mass P2 ≤ (e + 2 ^ (-s)) * mass P :=
    mul_le_mul_of_nonneg_left hmass2 (by positivity)
  have e2 : dev P2 Vh T ≤ (e + 2 ^ (-s)) * mass P2 + ((e + 2 ^ (-s)) * mass P2 +
      ((e + 2 ^ (-s)) * mass P2 + ((e + 2 ^ (-s)) * mass P2 + 2 * ε + 2 * (δ + ε))) +
        2 * (δ + ε)) + 2 * (δ + ε) := hfin.trans step5
  linarith

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **Merge, good row second** ([Li17, Claim 5.5] with [Li17, Theorem 4.2], case `h = 2`). The
first row only has to be close to uniform; the tampered `R₁`-output `Rn'` is fixed together with
the seed `Rn` (the bound of `round` only uses the distance of the seed itself). -/
theorem merge_good2 {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α} {B : Ω → β} {C : Ω → ζ}
    (hM : Markov P A C B) {sl : νV → σ1}
    (hsl : ∀ r', ((univ.filter fun v => sl v = r').card : ℝ) * Fintype.card σ1 = Fintype.card νV)
    {Ew : νR → σ1 → ρN} {Eq : νV → ρN → νO} {Er : νR → νO → νT} {Es : νS → νT → νV}
    {PA : Ω → π} (hPA : Side A C PA) {V1 V2 V1' V2' : Ω → νV} (hV1 : Side PA C V1)
    (hV2 : Side PA C V2) (hV1' : Side PA C V1') (hV2' : Side PA C V2')
    {R1 R1' R2 R2' : Ω → νR} (hR1s : Side B C R1) (hR1s' : Side B C R1') (hR2s : Side B C R2)
    (hR2s' : Side B C R2') {S S' : Ω → νS} (hSs : Side A C S) (hSs' : Side A C S')
    {e s ε δ nV nR nS mσ mN mO mT kw kq kr ks : ℝ} (he : 0 ≤ e)
    (hEw : IsSExt Ew kw e) (hEq : IsSExt Eq kq e) (hEr : IsSExt Er kr e) (hEs : IsSExt Es ks e)
    (hcV : (Fintype.card νV : ℝ) = 2 ^ nV) (hcR : (Fintype.card νR : ℝ) = 2 ^ nR)
    (hcS : (Fintype.card νS : ℝ) = 2 ^ nS) (hcσ : (Fintype.card σ1 : ℝ) ≤ 2 ^ mσ)
    (hcN : (Fintype.card ρN : ℝ) ≤ 2 ^ mN) (hcO : (Fintype.card νO : ℝ) ≤ 2 ^ mO)
    (hcT : (Fintype.card νT : ℝ) ≤ 2 ^ mT)
    (hkw : kw + s ≤ nR - 2 - mN) (hkq : kq + s ≤ nV - 2 - 2 * mσ - mO)
    (hkr : kr + s ≤ nR - 2 - mT) (hks : ks + s ≤ nS - 2 - nV)
    (hdV1 : dev P V1 C ≤ ε) (hgood : dev P V2 (fun ω => (C ω, V2' ω)) ≤ ε)
    (hR1 : dev P R1 C ≤ δ) (hR2 : dev P R2 (fun ω => (C ω, (R1 ω, R1' ω))) ≤ δ)
    (hS : dev P S (fun ω => ((C ω, ((R1 ω, R1' ω), (R2 ω, R2' ω))), PA ω)) ≤ δ)
    (hsmall : 4 * ε + 4 * δ ≤ mass P) :
    dev P (fun ω => mergeRow sl Ew Eq Er Es (V1 ω) (V2 ω) (R1 ω) (R2 ω) (S ω))
      (fun ω => ((C ω, ((R1 ω, R1' ω), (R2 ω, R2' ω))),
        mergeRow sl Ew Eq Er Es (V1' ω) (V2' ω) (R1' ω) (R2' ω) (S' ω))) ≤
      4 * (e + 2 ^ (-s)) * mass P + 9 * ε + 6 * δ := by
  have hε0 : 0 ≤ ε := (dev_nonneg _ _ _).trans hgood
  have hδ0 : 0 ≤ δ := (dev_nonneg _ _ _).trans hR1
  have hV1A := hPA.trans hV1
  have hV2A := hPA.trans hV2
  have hV1A' := hPA.trans hV1'
  have hV2A' := hPA.trans hV2'
  have hmN : (0 : ℝ) ≤ mN := by
    have h1 : (1 : ℝ) ≤ 2 ^ mN := le_trans (by exact_mod_cast Fintype.card_pos) hcN
    by_contra hneg; push_neg at hneg
    have : (2 : ℝ) ^ mN < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
    linarith
  -- cap `V₂` at `(C, V₂')`
  obtain ⟨g2, hg2⟩ := hV2A
  obtain ⟨g2', hg2'⟩ := hV2A'
  have hMz : Markov P A (fun ω => (C ω, V2' ω)) B := markov_addA hP hM ⟨g2', hg2'⟩
  obtain ⟨w, hw, hloss, hMw, hent⟩ := exists_cap hP (markov_symm hMz)
    (fun a (cv : ζ × νV) => g2 a cv.1) (fun ω => hg2 ω) hgood (by linarith)
  set P2 : Ω → ℝ := fun ω => P ω * w (A ω) (C ω, V2' ω) with hP2
  have h0 : ∀ ω, 0 ≤ P2 ω := fun ω => mul_nonneg (hP ω) (hw _ _).1
  have h1 : ∀ ω, P2 ω ≤ P ω := fun ω => mul_le_of_le_one_right (hP ω) (hw _ _).2
  have hmass2 : mass P2 ≤ mass P := sum_le_sum fun ω _ => h1 ω
  have hM2 : Markov P2 A C B := by
    have := markov_symm (markov_mul hP (fun a c => w a (c, g2' a c)) (markov_symm hM))
    have e : (fun ω => P ω * (fun a c => w a (c, g2' a c)) (A ω) (C ω)) = P2 := by
      funext ω; simp only [hP2, hg2' ω]
    rwa [e] at this
  have hlogV : Real.logb 2 (Fintype.card νV) = nV := by
    rw [hcV, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlogV] at hent
  have hV2A : Side A C V2 := ⟨g2, hg2⟩
  have hV2A' : Side A C V2' := ⟨g2', hg2'⟩
  have hloss2 : mass P - mass P2 ≤ ε := hloss
  -- the variables
  set S1 : Ω → σ1 := fun ω => sl (V1 ω) with hS1d
  set S1' : Ω → σ1 := fun ω => sl (V1' ω) with hS1d'
  set Rn : Ω → ρN := fun ω => Ew (R1 ω) (S1 ω) with hRnd
  set Rn' : Ω → ρN := fun ω => Ew (R1' ω) (S1' ω) with hRnd'
  set out : Ω → νO := fun ω => Eq (V2 ω) (Rn ω) with houtd
  set out' : Ω → νO := fun ω => Eq (V2' ω) (Rn' ω) with houtd'
  set Vt : Ω → νT := fun ω => Er (R2 ω) (out ω) with hVtd
  set Vt' : Ω → νT := fun ω => Er (R2' ω) (out' ω) with hVtd'
  have sS1 : Side A C S1 := hV1A.map sl
  have sS1' : Side A C S1' := hV1A'.map sl
  -- Step 2: `Rn = E_w(R₁, S₁)` at `C`, fix nothing then `(S₁, S₁')`
  set C2 : Ω → (ζ × Unit) × (σ1 × σ1) := fun ω => ((C ω, ()), (S1 ω, S1' ω)) with hC2
  have step2 : dev P2 Rn C2 ≤ (e + 2 ^ (-s)) * mass P2 + 2 * ε + 2 * (δ + ε) := by
    have hD : dev P2 S1 C ≤ 2 * ε := by
      have a1 := dev_le_weights h1 S1 C
      have a2 : dev P S1 C ≤ dev P V1 C := dev_out_le P V1 C sl hsl
      linarith
    have hXd : dev P2 R1 C ≤ δ + ε := by have := dev_le_weights h1 R1 C; linarith
    have hU : (Fintype.card Unit : ℝ) ≤ 2 ^ mN := by
      simp only [Fintype.card_unit, Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) hmN
    exact cround h0 (markov_symm hM2) hR1s sS1 ((det_const C ()).side B)
      (sS1.app2 Prod.mk sS1') he hEw hD hXd hcR hU hkw (by linarith)
  -- Step 3: `out = E_q(V₂, Rn)` at `C₂' = (C₂, V₂')`, fix nothing then `(Rn, Rn', R₁, R₁')`
  have dC2C : Det C2 C := ⟨fun p => p.1.1, fun _ => rfl⟩
  have dC2S1 : Det C2 S1 := ⟨fun p => p.2.1, fun _ => rfl⟩
  have dC2S1' : Det C2 S1' := ⟨fun p => p.2.2, fun _ => rfl⟩
  have hMC2 : Markov P2 A C2 B :=
    markov_addA h0 (markov_addB h0 hM2 ((det_const C ()).side B))
      ((sS1.app2 Prod.mk sS1').refine ⟨fun p => p.1, fun _ => rfl⟩)
  set C2' : Ω → ((ζ × Unit) × (σ1 × σ1)) × νV := fun ω => (C2 ω, V2' ω) with hC2'
  have hMC2' : Markov P2 A C2' B := markov_addA h0 hMC2 (hV2A'.refine dC2C)
  have dC2'C2 : Det C2' C2 := ⟨fun p => p.1, fun _ => rfl⟩
  have dC2'C : Det C2' C := Det.refine dC2'C2 dC2C
  have hRnC2 : Side B C2 Rn := (hR1s.refine dC2C).app2 Ew (dC2S1.side B)
  have hRnC2' : Side B C2' Rn := hRnC2.refine dC2'C2
  have hRn'C2' : Side B C2' Rn' :=
    (hR1s'.refine dC2'C).app2 Ew ((Det.refine dC2'C2 dC2S1').side B)
  set G3 : Ω → ρN × (ρN × (νR × νR)) := fun ω => (Rn ω, (Rn' ω, (R1 ω, R1' ω))) with hG3
  have hG3C2' : Side B C2' G3 :=
    hRnC2'.app2 Prod.mk (hRn'C2'.app2 Prod.mk ((hR1s.refine dC2'C).app2 Prod.mk
      (hR1s'.refine dC2'C)))
  have hD3 : dev P2 Rn C2' ≤ (e + 2 ^ (-s)) * mass P2 + 2 * ε + 2 * (δ + ε) := by
    rw [show dev P2 Rn C2' = dev P2 Rn C2 from
      dev_add_other h0 hMC2 hRnC2 (hV2A'.refine dC2C)]
    exact step2
  have hH3 : CondMinEnt P2 V2 (fun ω => (C2' ω, ())) (kq + s) := by
    have hc2 : (Fintype.card (σ1 × σ1) : ℝ) ≤ 2 ^ (mσ + mσ) := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num)]
      exact mul_le_mul hcσ hcσ (Nat.cast_nonneg _) (by positivity)
    have e1 : CondMinEnt P2 V2 (fun ω => ((C ω, V2' ω), (S1 ω, S1' ω))) (nV - 2 - (mσ + mσ)) :=
      condMinEnt_pair h0 (fun ω => (S1 ω, S1' ω)) hc2 hent
    have hO : (0 : ℝ) ≤ mO := by
      have h1 : (1 : ℝ) ≤ 2 ^ mO := le_trans (by exact_mod_cast Fintype.card_pos) hcO
      by_contra hneg; push_neg at hneg
      have : (2 : ℝ) ^ mO < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
      linarith
    refine condMinEnt_mono (by linarith) h0 (condMinEnt_of_fn
      (fun p : (ζ × νV) × (σ1 × σ1) => ((((p.1.1, ()), p.2), p.1.2), ())) (fun _ => rfl) e1)
  set C3 : Ω → ((((ζ × Unit) × (σ1 × σ1)) × νV) × Unit) × (ρN × (ρN × (νR × νR))) :=
    fun ω => ((C2' ω, ()), G3 ω) with hC3
  have step3 : dev P2 out C3 ≤ (e + 2 ^ (-s)) * mass P2 +
      ((e + 2 ^ (-s)) * mass P2 + 2 * ε + 2 * (δ + ε)) :=
    round h0 hMC2' (hV2A.refine dC2'C) hRnC2' ((det_const C2' ()).side A) hG3C2' he hEq hD3 hH3
  -- Step 4: `Vt = E_r(R₂, out)` at `C₃`, fix `Vt'` then `out`
  have hMC3 : Markov P2 A C3 B :=
    markov_addB h0 (markov_addA h0 hMC2' ((det_const C2' ()).side A))
      (hG3C2'.refine ⟨fun p => p.1, fun _ => rfl⟩)
  have dC3C2' : Det C3 C2' := ⟨fun p => p.1.1, fun _ => rfl⟩
  have dC3C : Det C3 C := Det.refine dC3C2' dC2'C
  have dC3V2' : Det C3 V2' := ⟨fun p => p.1.1.2, fun _ => rfl⟩
  have dC3Rn : Det C3 Rn := ⟨fun p => p.2.1, fun _ => rfl⟩
  have dC3Rn' : Det C3 Rn' := ⟨fun p => p.2.2.1, fun _ => rfl⟩
  have dC3out' : Det C3 out' := Det.app2 Eq dC3V2' dC3Rn'
  have hR2C3 : Side B C3 R2 := hR2s.refine dC3C
  have houtC3 : Side A C3 out := (hV2A.refine dC3C).app2 Eq (dC3Rn.side A)
  have hVt'C3 : Side B C3 Vt' := (hR2s'.refine dC3C).app2 Er (dC3out'.side B)
  obtain ⟨q1, hq1⟩ := hV1A
  obtain ⟨q1', hq1'⟩ := hV1A'
  have hXd4 : dev P2 R2 C3 ≤ δ + ε := by
    have a1 := dev_le_weights h1 R2 C3
    set W : Ω → (νV × νV) × (νV × νV) := fun ω => ((V1 ω, V1' ω), (V2 ω, V2' ω)) with hW
    have a2 : dev P R2 C3 ≤ dev P R2 (fun ω => ((C ω, (R1 ω, R1' ω)), W ω)) := by
      refine dev_le_of_ae (fun p : (ζ × (νR × νR)) × ((νV × νV) × (νV × νV)) =>
        (((((p.1.1, ()), (sl p.2.1.1, sl p.2.1.2)), p.2.2.2), ()),
          (Ew p.1.2.1 (sl p.2.1.1), (Ew p.1.2.2 (sl p.2.1.2), (p.1.2.1, p.1.2.2))))) fun _ _ => rfl
    have hMR : Markov P A (fun ω => (C ω, (R1 ω, R1' ω))) B :=
      markov_addB hP hM (hR1s.app2 Prod.mk hR1s')
    have dR : Det (fun ω => (C ω, (R1 ω, R1' ω))) C := ⟨fun p => p.1, fun _ => rfl⟩
    have hWs : Side A (fun ω => (C ω, (R1 ω, R1' ω))) W :=
      Side.refine dR (Side.app2 Prod.mk (Side.app2 Prod.mk (⟨q1, hq1⟩ : Side A C V1)
        (⟨q1', hq1'⟩ : Side A C V1')) (hV2A.app2 Prod.mk hV2A'))
    have a3 : dev P R2 (fun ω => ((C ω, (R1 ω, R1' ω)), W ω)) =
        dev P R2 (fun ω => (C ω, (R1 ω, R1' ω))) :=
      dev_add_other hP hMR (hR2s.refine dR) hWs
    linarith
  set C4 := fun ω => ((C3 ω, Vt' ω), out ω) with hC4
  have step4 : dev P2 Vt C4 ≤ (e + 2 ^ (-s)) * mass P2 + ((e + 2 ^ (-s)) * mass P2 +
      ((e + 2 ^ (-s)) * mass P2 + 2 * ε + 2 * (δ + ε))) + 2 * (δ + ε) :=
    cround h0 (markov_symm hMC3) hR2C3 houtC3 hVt'C3 houtC3 he hEr step3 hXd4 hcR hcT hkr
      (by linarith)
  -- Step 5: `V̂ = E_s(S, Vt)` at `C₄`, fix `V̂'` then `(Vt, R₂, R₂')`
  have hMC3' : Markov P2 A (fun ω => (C3 ω, Vt' ω)) B := markov_addB h0 hMC3 hVt'C3
  have dC4a : Det C4 (fun ω => (C3 ω, Vt' ω)) := ⟨fun p => p.1, fun _ => rfl⟩
  have dC4C3 : Det C4 C3 := Det.refine dC4a ⟨fun p => p.1, fun _ => rfl⟩
  have dC4C : Det C4 C := Det.refine dC4C3 dC3C
  have hMC4 : Markov P2 A C4 B :=
    markov_addA h0 hMC3' (houtC3.refine ⟨fun p => p.1, fun _ => rfl⟩)
  have dC4Vt' : Det C4 Vt' := Det.refine dC4a ⟨fun p => p.2, fun _ => rfl⟩
  have dC4out : Det C4 out := ⟨fun p => p.2, fun _ => rfl⟩
  have hSC4 : Side A C4 S := hSs.refine dC4C
  have hVtC4 : Side B C4 Vt := (hR2s.refine dC4C).app2 Er (dC4out.side B)
  have hVh'C4 : Side A C4 (fun ω => Es (S' ω) (Vt' ω)) :=
    (hSs'.refine dC4C).app2 Es (dC4Vt'.side A)
  have hG5C4 : Side B C4 (fun ω => (Vt ω, (R2 ω, R2' ω))) :=
    hVtC4.app2 Prod.mk ((hR2s.refine dC4C).app2 Prod.mk (hR2s'.refine dC4C))
  obtain ⟨f1, hf1⟩ := hV1
  obtain ⟨f2, hf2⟩ := hV2
  obtain ⟨f1', hf1'⟩ := hV1'
  obtain ⟨f2', hf2'⟩ := hV2'
  have hXd5 : dev P2 S C4 ≤ δ + ε := by
    have a1 := dev_le_weights h1 S C4
    have a2 : dev P S C4 ≤
        dev P S (fun ω => ((C ω, ((R1 ω, R1' ω), (R2 ω, R2' ω))), PA ω)) := by
      refine dev_le_of_ae (fun p : (ζ × ((νR × νR) × (νR × νR))) × π =>
        ((((((((p.1.1, ()), (sl (f1 p.2 p.1.1), sl (f1' p.2 p.1.1))), f2' p.2 p.1.1), ()),
          (Ew p.1.2.1.1 (sl (f1 p.2 p.1.1)), (Ew p.1.2.1.2 (sl (f1' p.2 p.1.1)),
            (p.1.2.1.1, p.1.2.1.2)))),
          Er p.1.2.2.2 (Eq (f2' p.2 p.1.1) (Ew p.1.2.1.2 (sl (f1' p.2 p.1.1))))),
          Eq (f2 p.2 p.1.1) (Ew p.1.2.1.1 (sl (f1 p.2 p.1.1)))))) fun ω _ => ?_
      simp only [hC4, hC3, hC2', hC2, hG3, hVtd', houtd', houtd, hRnd', hRnd, hS1d', hS1d,
        hf1 ω, hf2 ω, hf1' ω, hf2' ω]
    linarith
  have step5 := cround h0 hMC4 hSC4 hVtC4 hVh'C4 hG5C4 he hEs step4 hXd5 hcS
    (le_of_eq hcV) hks (by linarith)
  set Vh : Ω → νV := fun ω => mergeRow sl Ew Eq Er Es (V1 ω) (V2 ω) (R1 ω) (R2 ω) (S ω)
    with hVhd
  set T : Ω → (ζ × ((νR × νR) × (νR × νR))) × νV := fun ω => ((C ω, ((R1 ω, R1' ω),
    (R2 ω, R2' ω))), mergeRow sl Ew Eq Er Es (V1' ω) (V2' ω) (R1' ω) (R2' ω) (S' ω)) with hTd
  have hfin : dev P2 Vh T ≤ dev P2 (fun ω => Es (S ω) (Vt ω))
      (fun ω => ((C4 ω, Es (S' ω) (Vt' ω)), (Vt ω, (R2 ω, R2' ω)))) := by
    refine dev_le_of_ae (fun p => ((p.1.1.1.1.1.1.1.1.1, ((p.1.1.1.1.2.2.2.1,
      p.1.1.1.1.2.2.2.2), (p.2.2.1, p.2.2.2))), p.1.2)) fun ω _ => ?_
    rfl
  have hback := dev_le_weights' h1 Vh T
  have e1 : (e + 2 ^ (-s)) * mass P2 ≤ (e + 2 ^ (-s)) * mass P :=
    mul_le_mul_of_nonneg_left hmass2 (by positivity)
  have e2 : dev P2 Vh T ≤ (e + 2 ^ (-s)) * mass P2 + ((e + 2 ^ (-s)) * mass P2 +
      ((e + 2 ^ (-s)) * mass P2 + ((e + 2 ^ (-s)) * mass P2 + 2 * ε + 2 * (δ + ε))) +
        2 * (δ + ε)) + 2 * (δ + ε) := hfin.trans step5
  linarith

end Prob
