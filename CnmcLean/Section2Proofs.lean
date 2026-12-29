/-
# Section 2: games and views (Appendix A.1, "The view of an adversary")

The proofs work with the view of a deterministic adversary. This file proves that security in the
sense of `Section2.lean` is equivalent to a bound on the distance of the views.
-/
import CnmcLean.SD

open Finset Classical

namespace Paper

noncomputable section

/-! ### Views -/

section Views

variable {Query Ans Out : Type}

/-- The view: the sequence of the answers that the algorithm receives. -/
def Algorithm.view (O : Flag → Query → Ans × Flag) :
    {q : ℕ} → Algorithm Query Ans Out q → Flag → List Ans
  | _, .output _, _ => []
  | _, .query f next, flag => (O flag f).1 :: (next (O flag f).1).view O (O flag f).2

/-- The output of a deterministic algorithm, as a function of its view (`none` if the list is too
short to be a view). -/
def Algorithm.outOf : {q : ℕ} → Algorithm Query Ans Out q → List Ans → Option Out
  | _, .output o, _ => some o
  | _, .query _ _, [] => none
  | _, .query _ next, a :: h => (next a).outOf h

lemma Algorithm.outOf_view (O : Flag → Query → Ans × Flag) {q : ℕ}
    (a : Algorithm Query Ans Out q) (s : Flag) : a.outOf (a.view O s) = some (a.run O s) := by
  induction a generalizing s with
  | output o => rfl
  | query f next ih => exact ih _ _

/-- The algorithm that asks the same queries and outputs its view, after the answers `h`. -/
def Algorithm.record : {q : ℕ} → Algorithm Query Ans Out q → List Ans →
    Algorithm Query Ans (List Ans) q
  | _, .output _, h => .output h
  | _, .query f next, h => .query f fun a => (next a).record (h ++ [a])

lemma Algorithm.run_record (O : Flag → Query → Ans × Flag) {q : ℕ}
    (a : Algorithm Query Ans Out q) (h : List Ans) (s : Flag) :
    (a.record h).run O s = h ++ a.view O s := by
  induction a generalizing s h with
  | output o => simp [record, run, view]
  | query f next ih => simp [record, run, view, ih]

/-- The algorithm that runs `a` and applies `F` to its output. -/
def Algorithm.post {Out' : Type} (F : Out → Out') :
    {q : ℕ} → Algorithm Query Ans Out q → Algorithm Query Ans Out' q
  | _, .output o => .output (F o)
  | _, .query f next => .query f fun a => (next a).post F

lemma Algorithm.run_post {Out' : Type} (F : Out → Out') (O : Flag → Query → Ans × Flag) {q : ℕ}
    (a : Algorithm Query Ans Out q) (s : Flag) : (a.post F).run O s = F (a.run O s) := by
  induction a generalizing s with
  | output o => rfl
  | query f next ih => exact ih _ _

end Views

variable {t : ℕ} {Sg : Fin t → Type} {M : Type}

/-! ### The advantage as a statistical distance -/

/-- For two bits, the statistical distance is the difference of the probabilities of `1`. -/
lemma SD_bool (P P' : PMF Bool) : SD P P' = |(P true).toReal - (P' true).toReal| := by
  have h := tsum_toReal P
  have h' := tsum_toReal P'
  rw [tsum_fintype, Fintype.sum_bool] at h h'
  unfold SD
  rw [tsum_fintype, Fintype.sum_bool,
    show (P false).toReal - (P' false).toReal = -((P true).toReal - (P' true).toReal) by linarith,
    abs_neg]
  ring

/-- The advantage is the statistical distance of the two output bits. -/
lemma Code.advantage_eq {q : ℕ} (C : Code Sg M) (kind : Kind) (A : Adversary Sg M q) (μ₀ μ₁ : M) :
    C.advantage kind A μ₀ μ₁ = SD (Tamper kind C A μ₀ μ₁ false) (Tamper kind C A μ₀ μ₁ true) :=
  (SD_bool _ _).symm

/-- The same in the CRS model. -/
lemma CRSCode.advantage_eq {Crs : Type} {q : ℕ} (C : CRSCode Crs Sg M) (kind : Kind)
    (A : Crs → Adversary Sg M q) (μ₀ μ₁ : M) :
    C.advantage kind A μ₀ μ₁ = SD (C.Tamper kind A μ₀ μ₁ false) (C.Tamper kind A μ₀ μ₁ true) :=
  (SD_bool _ _).symm

lemma Code.advantage_le_one {q : ℕ} (C : Code Sg M) (kind : Kind) (A : Adversary Sg M q)
    (μ₀ μ₁ : M) : C.advantage kind A μ₀ μ₁ ≤ 1 :=
  (C.advantage_eq kind A μ₀ μ₁).trans_le (SD_le_one _ _)

lemma Tamper_eq {q : ℕ} (kind : Kind) (C : Code Sg M)
    (A : Adversary Sg M q) (μ₀ μ₁ : M) (b : Bool) :
    Tamper kind C A μ₀ μ₁ b = (A μ₀ μ₁).bind fun a =>
      (C.Enc (if b then μ₁ else μ₀)).map
        fun γ => a.run (oracle kind C.Dec μ₀ μ₁ γ) .alive := by
  unfold Tamper
  change (C.Enc _).bind (fun γ => (A μ₀ μ₁).bind fun a => PMF.pure _) = _
  rw [PMF.bind_comm]
  rfl

/-- Appendix A.1: the code is `(q, ε)`-secure if and only if, for every deterministic adversary
with at most `q` queries, the views of `Enc(μ₀)` and `Enc(μ₁)` have distance at most `ε`. -/
theorem Code.isSecure_iff_views (C : Code Sg M) (kind : Kind) (q : ℕ) (ε : ℝ) :
    C.IsSecure kind q ε ↔ ∀ μ₀ μ₁ : M, μ₀ ≠ μ₁ →
      ∀ a : Algorithm (Tampering Sg) (Answer Sg M) Bool q,
      SD ((C.Enc μ₀).map fun γ => a.view (oracle kind C.Dec μ₀ μ₁ γ) .alive)
        ((C.Enc μ₁).map fun γ => a.view (oracle kind C.Dec μ₀ μ₁ γ) .alive) ≤ ε := by
  constructor
  · intro h μ₀ μ₁ hne a
    -- for every set `E` of views, consider the adversary that outputs `1` iff its view is in `E`
    refine SD_le_of_events fun E => ?_
    let F : List (Answer Sg M) → Bool := fun v => decide (v ∈ E)
    have h1 := h μ₀ μ₁ hne (fun _ _ => PMF.pure ((a.record []).post F))
    rw [C.advantage_eq] at h1
    have hT : ∀ b, Tamper kind C (fun _ _ => PMF.pure ((a.record []).post F)) μ₀ μ₁ b =
        ((C.Enc (if b then μ₁ else μ₀)).map
          fun γ => a.view (oracle kind C.Dec μ₀ μ₁ γ) .alive).map F := by
      intro b
      rw [Tamper_eq, PMF.pure_bind, PMF.map_comp]
      refine congrArg (fun G => PMF.map G _) (funext fun γ => ?_)
      simp [Algorithm.run_post, Algorithm.run_record]
    have h2 := event_le_add_SD
      (Tamper kind C (fun _ _ => PMF.pure ((a.record []).post F)) μ₀ μ₁ false)
      (Tamper kind C (fun _ _ => PMF.pure ((a.record []).post F)) μ₀ μ₁ true) {true}
    have hE : F ⁻¹' {true} = E := by ext v; simp [F]
    simp only [hT] at h1 h2
    rw [PMF.toOuterMeasure_map_apply F, PMF.toOuterMeasure_map_apply F, hE] at h2
    exact h2.trans (add_le_add_right h1 _)
  · intro h μ₀ μ₁ hne A
    rw [C.advantage_eq, Tamper_eq, Tamper_eq]
    refine SD_bind_le _ _ _ fun a _ => ?_
    have h1 := h μ₀ μ₁ hne a
    -- the output is a function of the view
    refine (SD_le_of_events fun E => ?_ : _ ≤ SD _ _).trans h1
    have e : ∀ P : PMF (Word Sg),
        (P.map fun γ => a.run (oracle kind C.Dec μ₀ μ₁ γ) .alive).toOuterMeasure E =
        (P.map fun γ => a.view (oracle kind C.Dec μ₀ μ₁ γ) .alive).toOuterMeasure
          {v | ∃ o ∈ E, a.outOf v = some o} := by
      intro P
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      congr 1
      ext γ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Algorithm.outOf_view, Option.some.injEq,
        exists_eq_right']
    rw [e, e]
    exact event_le_add_SD _ _ _

end

end Paper
