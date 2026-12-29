/-
# The random code in the CRS model (Remark D.14), and the example after Theorem 5.2

The string `crs` is the table of the decoder: `crs γ = some μ` if `γ` is a point of `Γ` with label
`μ`, and `crs γ = none` if `γ ∉ Γ`. This is the list of the points of `Γ` with their labels.
-/
import CnmcLean.Remarks.CRS
import CnmcLean.PaperTheorems

open Finset

namespace Cnmc

namespace ThreeState

variable {Q M : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [Nonempty M]

open scoped Classical in
/-- The law of `(Pres, lab)` in Construction 5.1: `Pres` is `p`-random, i.e. every point is kept
independently with probability `p`, and `lab` is uniform and independent of `Pres`. -/
noncomputable def presLab (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Finset (Word 3 Q) × (Word 3 Q → M)) :=
  PMF.ofFintype (fun s => ENNReal.ofReal
      (presWeight p s.1 / (Fintype.card M : ℝ) ^ Fintype.card (Word 3 Q))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => div_nonneg (wt_nonneg hp hp1 s.1) (by positivity),
      Fintype.sum_prod_type]
    have := prob_true (Q := Q) (M := M) hp hp1
    simp only [prob, ite_true] at this
    rw [this, ENNReal.ofReal_one])

/-- `presLab` has the probabilities of `prob`, which Theorem 5.2 uses. -/
lemma presLab_event (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (good : Finset (Word 3 Q) → (Word 3 Q → M) → Prop) :
    ((presLab (Q := Q) (M := M) p hp hp1).toOuterMeasure {s | good s.1 s.2}).toReal =
      prob p good := by
  classical
  rw [Paper.event_toReal, tsum_fintype, Fintype.sum_prod_type, prob]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun lab _ => ?_
  by_cases h : good A lab
  · rw [Set.indicator_of_mem (by exact h), ite_eq_left h]
    exact ENNReal.toReal_ofReal (div_nonneg (wt_nonneg hp hp1 A) (by positivity))
  · rw [Set.indicator_of_notMem (by exact h), ite_eq_right h]

open scoped Classical in
/-- **The random code with a CRS (Remark D.14).** `Gen` samples `Pres` and `lab`, and outputs the
points of `Γ` with their labels, as the function `dec Pres lab`. `Dec(crs, γ)` looks `γ` up.
`Enc(crs, μ)` outputs a uniformly random point with label `μ`, or a fixed point if there is none. -/
noncomputable def crsCode [Nonempty Q] (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Paper.CRSCode (Word 3 Q → Option M) (fun _ : Fin 3 => Q) M where
  Gen := (presLab p hp hp1).map fun s => dec s.1 s.2
  Enc crs μ := if h : (univ.filter fun γ => crs γ = some μ).Nonempty then Paper.unif _ h
    else PMF.pure (Classical.arbitrary _)
  Dec crs γ := crs γ

lemma crsCode_Enc [Nonempty Q] (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (crs : Word 3 Q → Option M) (μ : M)
    (Γμ : Finset (Word 3 Q)) (h : Γμ.Nonempty) (hmem : ∀ γ, γ ∈ Γμ ↔ crs γ = some μ) :
    (crsCode p hp hp1).Enc crs μ = Paper.unif Γμ h := by
  classical
  have e : (univ.filter fun γ => crs γ = some μ) = Γμ := by ext γ; simp [hmem]
  subst e
  simp only [crsCode]
  rw [dite_eq_left (by convert h)]

end ThreeState

end Cnmc

open Cnmc

namespace Paper

/-- `m^{-9/8}` is a probability. -/
lemma pRandom_mem (n : ℕ) : 0 ≤ ((2 ^ n : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) ∧
    ((2 ^ n : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 1 :=
  ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_two_pow)
    (by norm_num)⟩

/-- **Remark D.14**, correctness and security. For every `n ∈ 128ℕ` with `n ≥ 1536`, let `m = 2^n`.
The random code of Construction 5.1 with `p = m^{-9/8}`, whose table is the common reference string,
is `(1 - 2m^{-1/64})`-correct, and for every `q` it is `(q, ε')`-secure in the CRS model against the
super-strong oracle, with `ε' = 2m^{-1/64} + 2m^{-5/384} + 6q·m^{-3/128}`. -/
theorem remark_D_14 (n : ℕ) (hn : 128 ∣ n) (hn' : 1536 ≤ n) :
    let m : ℝ := ((2 ^ n : ℕ) : ℝ)
    let C : CRSCode (Word (fun _ : Fin 3 => Bits n) → Option (Bits (n / 128)))
        (fun _ : Fin 3 => Bits n) (Bits (n / 128)) :=
      ThreeState.crsCode (m ^ (-(9 / 8 : ℝ))) (pRandom_mem n).1 (pRandom_mem n).2
    C.IsCorrect (2 * m ^ (-(1 / 64 : ℝ))) ∧
      ∀ q : ℕ, C.IsSecure .superStrong q
        (2 * m ^ (-(1 / 64 : ℝ)) + 2 * m ^ (-(5 / 384 : ℝ)) + 6 * (q : ℝ) * m ^ (-(3 / 128 : ℝ))) := by
  classical
  intro m C
  have hm : 0 ≤ m := Nat.cast_nonneg _
  -- the good strings
  set good : Set (Word (fun _ : Fin 3 => Bits n) → Option (Bits (n / 128))) :=
    {crs | ∃ D : Code (fun _ : Fin 3 => Bits n) (Bits (n / 128)), D.Enc = C.Enc crs ∧ D.Dec = C.Dec crs ∧
      D.IsCNM .superStrong (fun q => min 1 (2 * m ^ (-(5 / 384 : ℝ)) +
        6 * (q : ℝ) * m ^ (-(3 / 128 : ℝ))))} with hgood
  have hprob : 1 - 2 * m ^ (-(1 / 64 : ℝ)) ≤ (C.Gen.toOuterMeasure good).toReal := by
    change _ ≤ (((ThreeState.presLab _ _ _).map _).toOuterMeasure good).toReal
    rw [PMF.toOuterMeasure_map_apply]
    refine (theorem_5_2 n hn hn').trans (le_trans (le_of_eq
      (ThreeState.presLab_event _ (pRandom_mem n).1 (pRandom_mem n).2 _).symm) ?_)
    refine ENNReal.toReal_mono (event_ne_top _ _) (MeasureTheory.measure_mono ?_)
    rintro ⟨Pres, lab⟩ ⟨D, hD, hE, hs⟩
    refine ⟨D, funext fun μ => ?_, hD, hs⟩
    obtain ⟨Γμ, h, hmem, hEμ⟩ := hE μ
    rw [hEμ]
    exact (ThreeState.crsCode_Enc _ _ _ _ μ Γμ h fun γ => by rw [hmem, hD]).symm
  refine ⟨C.isCorrect_of_good good hprob fun crs ⟨D, h1, h2, _⟩ => ⟨D, h1, h2⟩, fun q => ?_⟩
  rw [add_assoc]
  exact C.isSecure_of_good .superStrong good (by positivity) hprob fun crs ⟨D, h1, h2, h3⟩ =>
    ⟨D, h1, h2, fun μ₀ μ₁ hne A => (h3 q μ₀ μ₁ hne A).trans (min_le_right _ _)⟩

/-- **Remark D.14, one query, without a CRS.** For every 3-split-state code whose states take `m`
values, and for every pair `μ₀ ≠ μ₁`, there is an adversary that asks a single query to the strong or
to the super-strong oracle and has advantage at least `m^{-3}`. -/
theorem remark_D_14_attack {Sg : Fin 3 → Type} [∀ i, Fintype (Sg i)] {M : Type} (C : Code Sg M)
    {m : ℕ} (hm : ∀ i, Fintype.card (Sg i) = m) {kind : Kind} (hk : kind ≠ .weak) {μ₀ μ₁ : M}
    (hne : μ₀ ≠ μ₁) :
    ∃ A : Adversary Sg M 1, (m : ℝ) ^ (-3 : ℝ) ≤ C.advantage kind A μ₀ μ₁ := by
  classical
  have h := one_query_attack C hk hne
  rw [Fintype.card_pi, Finset.prod_congr rfl fun i _ => hm i, prod_const, card_univ,
    Fintype.card_fin] at h
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  exact_mod_cast h

/-- **Remark D.14, one query, in the CRS model.** For a `(1-ν)`-correct code the advantage is at least
`(1-ν)·m^{-3}`. -/
theorem remark_D_14_attack_crs {Crs : Type} {Sg : Fin 3 → Type} [∀ i, Fintype (Sg i)] {M : Type}
    (C : CRSCode Crs Sg M) {ν : ℝ} (hC : C.IsCorrect ν) {m : ℕ} (hm : ∀ i, Fintype.card (Sg i) = m)
    {kind : Kind} (hk : kind ≠ .weak) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁) :
    ∃ A : Crs → Adversary Sg M 1,
      (1 - ν) * (m : ℝ) ^ (-3 : ℝ) ≤ C.advantage kind A μ₀ μ₁ := by
  classical
  have h := one_query_attack_crs C hC hk hne
  rw [Fintype.card_pi, Finset.prod_congr rfl fun i _ => hm i, prod_const, card_univ,
    Fintype.card_fin] at h
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  exact_mod_cast h

/-- The arithmetic of the example `n = 9984`. -/
lemma example_bound {m : ℝ} (e : ∀ x : ℝ, m ^ x = (2 : ℝ) ^ (9984 * x)) {q : ℕ} (hq : q ≤ 2 ^ 102) :
    2 * m ^ (-(5 / 384 : ℝ)) + 6 * (q : ℝ) * m ^ (-(3 / 128 : ℝ)) < (2 : ℝ) ^ (-128 : ℝ) := by
  rw [e, e]
  have hq' : (q : ℝ) ≤ (2 : ℝ) ^ (102 : ℝ) := by
    rw [show (102 : ℝ) = ((102 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hq
  have a1 : 2 * (2 : ℝ) ^ (9984 * -(5 / 384) : ℝ) = (2 : ℝ) ^ (-129 : ℝ) := by
    rw [show (-129 : ℝ) = 1 + 9984 * -(5 / 384) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one]
  have a2 : (2 : ℝ) ^ (102 : ℝ) * (2 : ℝ) ^ (9984 * -(3 / 128) : ℝ) = (2 : ℝ) ^ (-132 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have a3 : (2 : ℝ) ^ (-129 : ℝ) = 8 * (2 : ℝ) ^ (-132 : ℝ) := by
    rw [show (-129 : ℝ) = 3 + -132 by norm_num, Real.rpow_add (by norm_num)]; norm_num
  have a4 : (2 : ℝ) ^ (-128 : ℝ) = 16 * (2 : ℝ) ^ (-132 : ℝ) := by
    rw [show (-128 : ℝ) = 4 + -132 by norm_num, Real.rpow_add (by norm_num)]; norm_num
  have a5 : (0 : ℝ) < (2 : ℝ) ^ (-132 : ℝ) := by positivity
  have a6 := mul_le_mul_of_nonneg_right hq'
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (9984 * -(3 / 128) : ℝ))
  rw [a2] at a6
  rw [a1, a3, a4]
  nlinarith

/-- **The example after Theorem 5.2**: `n = 9984 = 78·128`. The messages have `78` bits, the sampled
code is bad with probability at most `2^{-155}`, and `ε(q) < 2^{-128}` for every `q ≤ 2^{102}`. -/
theorem example_9984 :
    1 - (2 : ℝ) ^ (-155 : ℝ) ≤
      ThreeState.prob (Q := Bits 9984) (M := Bits 78) (((2 ^ 9984 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)))
        fun Pres lab => ∃ (C : Code (fun _ : Fin 3 => Bits 9984) (Bits 78)) (ε : ℕ → ℝ),
          C.Dec = ThreeState.dec Pres lab ∧
          (∀ μ, ∃ (Γμ : Finset (Word fun _ : Fin 3 => Bits 9984)) (h : Γμ.Nonempty),
            (∀ γ, γ ∈ Γμ ↔ C.Dec γ = some μ) ∧ C.Enc μ = unif Γμ h) ∧
          C.IsCNM .superStrong ε ∧ ∀ q : ℕ, q ≤ 2 ^ 102 → ε q < (2 : ℝ) ^ (-128 : ℝ) := by
  have e : ∀ x : ℝ, ((2 ^ 9984 : ℕ) : ℝ) ^ x = (2 : ℝ) ^ (9984 * x) := by
    intro x
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h := theorem_5_2 9984 (by norm_num) (by norm_num)
  have h1 : 2 * ((2 ^ 9984 : ℕ) : ℝ) ^ (-(1 / 64 : ℝ)) = (2 : ℝ) ^ (-155 : ℝ) := by
    rw [e, show (-155 : ℝ) = 1 + 9984 * -(1 / 64) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one]
  rw [h1] at h
  have hp := pRandom_mem 9984
  generalize ((2 ^ 9984 : ℕ) : ℝ) = m at e h hp ⊢
  refine h.trans (ThreeState.prob_mono hp.1 hp.2 fun Pres lab hC => ?_)
  obtain ⟨C, hD, hE, hs⟩ := hC
  refine ⟨C, _, hD, hE, hs, fun q hq => (min_le_right _ _).trans_lt ?_⟩
  exact example_bound e hq

end Paper
