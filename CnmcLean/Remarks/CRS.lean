/-
# Codes in the CRS model from a family of codes, and the one-query attack (Remarks 4.5, D.14)

* `CRSCode.isSecure_of_good`: if, with probability at least `1 - ν` over the string, the code for this
  string is `(q, ε)`-secure, then the CRS code is `(q, ν + ε)`-secure (averaging, Lemma A.1(d)).
* `one_query_attack`, `one_query_attack_crs`: every code with `N` words has a one-query adversary with
  advantage at least `1/N` against the strong and the super-strong oracle, and advantage at least
  `(1-ν)/N` for a `(1-ν)`-correct code in the CRS model.
-/
import CnmcLean.Lower.Results

open Finset Classical

namespace Paper

noncomputable section

variable {t : ℕ} {Sg : Fin t → Type} {M : Type}

/-! ### Averaging over the string -/

/-- Mixtures with the same weights: if the distance is at most `ε` on a set of probability at least
`1 - ν`, then the distance of the mixtures is at most `ν + ε`. -/
lemma SD_bind_le_good {α β : Type} (A : PMF α) (F F' : α → PMF β) (good : Set α) {ν ε : ℝ}
    (hε : 0 ≤ ε) (hgood : 1 - ν ≤ (A.toOuterMeasure good).toReal)
    (h : ∀ a ∈ good, SD (F a) (F' a) ≤ ε) : SD (A.bind F) (A.bind F') ≤ ν + ε := by
  refine SD_le_of_events fun E => ?_
  have key : (A.bind F).toOuterMeasure E + A.toOuterMeasure good ≤
      (A.bind F').toOuterMeasure E + ENNReal.ofReal ε + 1 := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    calc ∑' a, A a * (F a).toOuterMeasure E + ∑' a, good.indicator A a
        = ∑' a, (A a * (F a).toOuterMeasure E + good.indicator A a) := (tsum_add ..).symm
      _ ≤ ∑' a, (A a * (F' a).toOuterMeasure E + A a * ENNReal.ofReal ε + A a) := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : a ∈ good
          · rw [Set.indicator_of_mem ha, ← mul_add]
            gcongr
            rw [← ENNReal.ofReal_toReal (event_ne_top (F a) E),
              ← ENNReal.ofReal_toReal (event_ne_top (F' a) E),
              ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε]
            exact ENNReal.ofReal_le_ofReal ((event_le_add_SD _ _ E).trans (by linarith [h a ha]))
          · rw [Set.indicator_of_notMem ha, add_zero]
            have h1 : (F a).toOuterMeasure E ≤ 1 := by
              rw [← ENNReal.ofReal_toReal (event_ne_top (F a) E), ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (event_le_one _ _)
            calc A a * (F a).toOuterMeasure E ≤ A a * 1 := by gcongr
              _ = A a := mul_one _
              _ ≤ _ := le_add_self
      _ = _ := by
          rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, A.tsum_coe, one_mul]
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨event_ne_top _ _, ENNReal.ofReal_ne_top⟩, ENNReal.one_ne_top⟩) key
  rw [ENNReal.toReal_add (event_ne_top _ _) (event_ne_top _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨event_ne_top _ _, ENNReal.ofReal_ne_top⟩)
      ENNReal.one_ne_top,
    ENNReal.toReal_add (event_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε,
    ENNReal.toReal_one] at h2
  linarith

/-- **Averaging over the string.** Suppose that, for every string of a set `good` of probability at
least `1 - ν`, the algorithms `Enc(crs, ·)`, `Dec(crs, ·)` are those of a `(q, ε)`-secure code. Then
the CRS code is `(1-ν)`-correct and `(q, ν + ε)`-secure. -/
theorem CRSCode.isSecure_of_good {Crs : Type} (C : CRSCode Crs Sg M) (kind : Kind) {q : ℕ}
    (good : Set Crs) {ν ε : ℝ} (hε : 0 ≤ ε) (hgood : 1 - ν ≤ (C.Gen.toOuterMeasure good).toReal)
    (h : ∀ crs ∈ good, ∃ D : Code Sg M, D.Enc = C.Enc crs ∧ D.Dec = C.Dec crs ∧
      D.IsSecure kind q ε) : C.IsSecure kind q (ν + ε) := by
  intro μ₀ μ₁ hne A
  rw [C.advantage_eq]
  refine SD_bind_le_good C.Gen _ _ good hε hgood fun crs hcrs => ?_
  obtain ⟨D, hE, hD, hs⟩ := h crs hcrs
  have := hs μ₀ μ₁ hne (A crs)
  rw [D.advantage_eq] at this
  unfold Paper.Tamper at this
  rw [hE, hD] at this
  exact this

lemma CRSCode.isCorrect_of_good {Crs : Type} (C : CRSCode Crs Sg M) (good : Set Crs) {ν : ℝ}
    (hgood : 1 - ν ≤ (C.Gen.toOuterMeasure good).toReal)
    (h : ∀ crs ∈ good, ∃ D : Code Sg M, D.Enc = C.Enc crs ∧ D.Dec = C.Dec crs) :
    C.IsCorrect ν := by
  refine hgood.trans (ENNReal.toReal_mono (event_ne_top _ _) (MeasureTheory.measure_mono ?_))
  intro crs hcrs μ
  obtain ⟨D, hE, hD⟩ := h crs hcrs
  rw [← hE, ← hD]
  exact D.correct μ

/-! ### One query -/

/-- The query that maps every codeword to `γ*`. The answer is `same` if and only if `γ = γ*`. The
adversary outputs `1` if the answer is `same`. -/
def pointAlgorithm (γs : Word Sg) : Algorithm (Tampering Sg) (Answer Sg M) Bool 1 :=
  .query (fun i _ => γs i) fun a => .output (match a with | .same => true | _ => false)

lemma run_pointAlgorithm {kind : Kind} (hk : kind ≠ .weak) (Dec : Word Sg → Option M) (μ₀ μ₁ : M)
    (γs γ : Word Sg) :
    (pointAlgorithm (M := M) γs).run (oracle kind Dec μ₀ μ₁ γ) .alive = decide (γ = γs) := by
  have hf : (Tampering.apply (fun i _ => γs i) γ : Word Sg) = γs := rfl
  simp only [pointAlgorithm, Algorithm.run, oracle, hf]
  by_cases h : γs = γ
  · simp [h]
  · rw [ite_eq_right h, decide_eq_false (Ne.symm h)]
    cases Dec γs with
    | none => rfl
    | some μ =>
      cases kind
      · rfl
      · rfl
      · exact absurd rfl hk

/-- A distribution on a finite set gives probability at least `1/N` to some point. -/
lemma exists_likely {α : Type} [Fintype α] (P : PMF α) :
    ∃ a, (Fintype.card α : ℝ)⁻¹ ≤ (P a).toReal := by
  obtain ⟨a₀, -⟩ := P.support_nonempty
  have : Nonempty α := ⟨a₀⟩
  by_contra h
  push Not at h
  have h1 := tsum_toReal P
  rw [tsum_fintype] at h1
  have h2 : ∑ a, (P a).toReal < ∑ _a : α, (Fintype.card α : ℝ)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty fun a _ => h a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)] at h2
  linarith

lemma map_decide_eq (P : PMF (Word Sg)) (γs : Word Sg) :
    ((P.map fun γ => decide (γ = γs)) true) = P γs := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    show (fun γ => decide (γ = γs)) ⁻¹' {true} = {γs} by ext; simp,
    PMF.toOuterMeasure_apply_singleton]

variable [∀ i, Fintype (Sg i)]

/-- For a correct code there is a point `γ*` such that the one-query algorithm outputs `1` with
probability at least `1/N` for `μ₀`, and never for `μ₁`. -/
lemma exists_point (Enc : M → PMF (Word Sg)) (Dec : Word Sg → Option M)
    (hcor : ∀ μ, (do let γ ← Enc μ; return Dec γ) = PMF.pure (some μ)) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁) :
    ∃ γs : Word Sg, (Fintype.card (Word Sg) : ℝ)⁻¹ ≤ (Enc μ₀ γs).toReal ∧ Enc μ₁ γs = 0 := by
  obtain ⟨γs, h⟩ := exists_likely (Enc μ₀)
  refine ⟨γs, h, ?_⟩
  set C : Code Sg M := ⟨Enc, Dec, hcor⟩
  obtain ⟨γ₀, -⟩ := (Enc μ₀).support_nonempty
  have : Nonempty (Word Sg) := ⟨γ₀⟩
  have hpos : (0 : ℝ) < (Fintype.card (Word Sg) : ℝ)⁻¹ :=
    inv_pos.2 (by exact_mod_cast Fintype.card_pos)
  have h0 : γs ∈ (C.Enc μ₀).support := by
    rw [PMF.mem_support_iff]
    intro h0
    have : (Enc μ₀ γs).toReal = 0 := by rw [show Enc μ₀ γs = 0 from h0]; rfl
    linarith
  by_contra h1
  have h2 := C.dec_of_mem_support h0
  rw [C.dec_of_mem_support (μ := μ₁) ((PMF.mem_support_iff _ _).2 h1)] at h2
  exact hne (Option.some.inj h2).symm

/-- **One query (Remark D.14).** For every code and every pair `μ₀ ≠ μ₁` there is an adversary that
asks a single query to the strong or to the super-strong oracle and has advantage at least `1/N`,
where `N = ∏_i |Σ_i|` is the number of words. -/
theorem one_query_attack (C : Code Sg M) {kind : Kind} (hk : kind ≠ .weak) {μ₀ μ₁ : M}
    (hne : μ₀ ≠ μ₁) :
    ∃ A : Adversary Sg M 1, (Fintype.card (Word Sg) : ℝ)⁻¹ ≤ C.advantage kind A μ₀ μ₁ := by
  obtain ⟨γs, h0, h1⟩ := exists_point C.Enc C.Dec C.correct hne
  refine ⟨fun _ _ => PMF.pure (pointAlgorithm γs), ?_⟩
  unfold Code.advantage
  rw [Tamper_eq, Tamper_eq, PMF.pure_bind, PMF.pure_bind]
  simp only [run_pointAlgorithm hk, map_decide_eq, Bool.false_eq_true, ite_false, ite_true, h1]
  exact h0.trans (by simp)

/-- **One query in the CRS model (Remark D.14).** For a `(1-ν)`-correct code the advantage is at least
`(1-ν)/N`. -/
theorem one_query_attack_crs {Crs : Type} (C : CRSCode Crs Sg M) {ν : ℝ} (hC : C.IsCorrect ν)
    {kind : Kind} (hk : kind ≠ .weak) {μ₀ μ₁ : M} (hne : μ₀ ≠ μ₁) :
    ∃ A : Crs → Adversary Sg M 1,
      (1 - ν) * (Fintype.card (Word Sg) : ℝ)⁻¹ ≤ C.advantage kind A μ₀ μ₁ := by
  set good : Set Crs :=
    {crs | ∀ μ, (do let γ ← C.Enc crs μ; return C.Dec crs γ) = PMF.pure (some μ)} with hgood
  set N : ℝ := (Fintype.card (Word Sg) : ℝ) with hN
  -- for a good string ask the query for a likely codeword, otherwise output `0` without any query
  have h : ∀ crs, ∃ a : Algorithm (Tampering Sg) (Answer Sg M) Bool 1,
      good.indicator (fun _ => N⁻¹) crs ≤
          (((C.Enc crs μ₀).map fun γ => a.run (oracle kind (C.Dec crs) μ₀ μ₁ γ) .alive) true).toReal ∧
        ((C.Enc crs μ₁).map fun γ => a.run (oracle kind (C.Dec crs) μ₀ μ₁ γ) .alive) true = 0 := by
    intro crs
    by_cases hg : crs ∈ good
    · obtain ⟨γs, h0, h1⟩ := exists_point (C.Enc crs) (C.Dec crs) hg hne
      refine ⟨pointAlgorithm γs, ?_, ?_⟩
      · simp only [run_pointAlgorithm hk, map_decide_eq]
        rwa [Set.indicator_of_mem hg]
      · simp only [run_pointAlgorithm hk, map_decide_eq, h1]
    · have h0 : ∀ γ, (Algorithm.output false : Algorithm (Tampering Sg) (Answer Sg M) Bool 1).run
          (oracle kind (C.Dec crs) μ₀ μ₁ γ) .alive = false := fun _ => rfl
      refine ⟨.output false, ?_, ?_⟩
      · rw [Set.indicator_of_notMem hg]; exact ENNReal.toReal_nonneg
      · rw [map_eq_pure _ _ false fun γ _ => h0 γ]; simp
  choose a ha using h
  refine ⟨fun crs _ _ => PMF.pure (a crs), ?_⟩
  have hT : ∀ b, C.Tamper kind (fun crs _ _ => PMF.pure (a crs)) μ₀ μ₁ b = C.Gen.bind fun crs =>
      (C.Enc crs (if b then μ₁ else μ₀)).map
        fun γ => (a crs).run (oracle kind (C.Dec crs) μ₀ μ₁ γ) .alive := by
    intro b
    change C.Gen.bind (fun crs => (C.Enc crs _).bind fun γ => (PMF.pure (a crs)).bind _) = _
    simp only [PMF.pure_bind]
    rfl
  have h1 : C.Tamper kind (fun crs _ _ => PMF.pure (a crs)) μ₀ μ₁ true true = 0 := by
    rw [hT, PMF.bind_apply]
    refine tsum_eq_zero_iff.2 fun crs => ?_
    simp only [ite_true, (ha crs).2, mul_zero]
  have hN0 : 0 ≤ N⁻¹ := by positivity
  have h0 : (1 - ν) * N⁻¹ ≤ (C.Tamper kind (fun crs _ _ => PMF.pure (a crs)) μ₀ μ₁ false true).toReal := by
    have hle : C.Gen.toOuterMeasure good * ENNReal.ofReal N⁻¹ ≤
        C.Tamper kind (fun crs _ _ => PMF.pure (a crs)) μ₀ μ₁ false true := by
      rw [hT, PMF.bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun crs => ?_
      by_cases hg : crs ∈ good
      · rw [Set.indicator_of_mem hg]
        gcongr
        have h2 := (ha crs).1
        rw [Set.indicator_of_mem hg] at h2
        simp only [Bool.false_eq_true, ite_false]
        rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ true)]
        exact ENNReal.ofReal_le_ofReal h2
      · rw [Set.indicator_of_notMem hg, zero_mul]; exact zero_le
    have h3 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN0] at h3
    exact (mul_le_mul_of_nonneg_right hC hN0).trans h3
  unfold CRSCode.advantage
  rw [h1]
  exact h0.trans (by simp)

end

end Paper
