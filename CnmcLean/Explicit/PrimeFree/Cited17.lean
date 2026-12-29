/-
# The prime-free correlation breaker (L1♭) = [Li17, Lemma 5.3]

[Li17] X. Li, *Improved non-malleable extractors, non-malleable codes and independent source
extractors*, STOC 2017, arXiv:1608.00127, Lemma 5.3:

> There exists a constant `C > 1` such that for any `0 < ε < 1/2` and any `a, d ∈ ℕ` with
> `d ≥ C log a log(da/ε)`, there is an explicit function
> `AdvCB : {0,1}^d × {0,1}^d × {0,1}^a → {0,1}^{d/10}` such that, if `H∞(X), H∞(Y) ≥ 0.9d` and
> `(X, X')` is independent of `(Y, Y')`, then for any distinct `α, α'`,
> `(AdvCB(X,Y,α), AdvCB(X',Y',α'), Y, Y') ≈_ε (U, AdvCB(X',Y',α'), Y, Y')`.

This is the strong form `IsStrongCB cb (0.9 d) ε` of (L1) (`Cited.lean`), with another condition on
`d`. It is a hypothesis of the prime-free theorems, never an axiom. Three readings, each of which
makes the hypothesis weaker than the quoted statement (so the hypothesis follows from it):

* the output length is only asked to be at least `cv·d` (Li: `d/10`, i.e. `cv = 1/10` up to the
  floor; we keep `cv` free as for (L1));
* the advice length is at least `2` (for `a = 1` the condition `d ≥ C log a log(da/ε)` reads
  `d ≥ 0`, and the literal statement would ask for any error with one advice bit, which is false
  for small `d`; Li uses `a ≥ 2` implicitly);
* the statement is asked only for `d ≥ d₀`.

Logarithms are in base 2.
-/
import CnmcLean.Explicit.ExtParams

open Finset

namespace Cnmc

namespace Explicit

/-- (L1♭) = [Li17, Lemma 5.3], with the constants `C` and `cv`. -/
def CorrelationBreaker17 (C cv : ℝ) : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ (a : ℕ) (ε : ℝ), 2 ≤ a → 0 < ε → ε < 1 / 2 →
    C * Real.logb 2 a * Real.logb 2 (d * a / ε) ≤ d →
    ∃ (m : ℕ) (cb : (Fin d → Bool) → (Fin d → Bool) → (Fin a → Bool) → (Fin m → Bool)),
      cv * d ≤ m ∧ IsStrongCB cb (0.9 * d) ε

/-- (L1♭) with its constants. -/
def CitedL1flat : Prop := ∃ C cv : ℝ, 1 < C ∧ 0 < cv ∧ CorrelationBreaker17 C cv

/-- (L1♭) as an object: a family of correlation breakers `cb d a ε` of output length `len d a ε`,
with the properties of [Li17, Lemma 5.3] for `d ≥ d₀`. `CorrelationBreaker17 C cv` holds iff such a
family exists (`CorrelationBreaker17.fam`, `CB17Fam.correlationBreaker17`). -/
structure CB17Fam (C cv : ℝ) where
  d₀ : ℕ
  len : ℕ → ℕ → ℝ → ℕ
  cb : ∀ (d a : ℕ) (ε : ℝ), (Fin d → Bool) → (Fin d → Bool) → (Fin a → Bool) → (Fin (len d a ε) → Bool)
  spec : ∀ d : ℕ, d₀ ≤ d → ∀ (a : ℕ) (ε : ℝ), 2 ≤ a → 0 < ε → ε < 1 / 2 →
    C * Real.logb 2 a * Real.logb 2 (d * a / ε) ≤ d →
      cv * d ≤ len d a ε ∧ IsStrongCB (cb d a ε) (0.9 * d) ε

lemma CB17Fam.correlationBreaker17 {C cv : ℝ} (F : CB17Fam C cv) : CorrelationBreaker17 C cv :=
  ⟨F.d₀, fun d hd a ε ha h0 h1 h2 => ⟨_, F.cb d a ε, F.spec d hd a ε ha h0 h1 h2⟩⟩

/-- A choice of the objects of (L1♭). -/
lemma CorrelationBreaker17.fam {C cv : ℝ} (h : CorrelationBreaker17 C cv) :
    Nonempty (CB17Fam C cv) := by
  classical
  obtain ⟨d₀, hd⟩ := h
  have : ∀ (d a : ℕ) (ε : ℝ), ∃ (m : ℕ)
      (cb : (Fin d → Bool) → (Fin d → Bool) → (Fin a → Bool) → (Fin m → Bool)),
      d₀ ≤ d → 2 ≤ a → 0 < ε → ε < 1 / 2 → C * Real.logb 2 a * Real.logb 2 (d * a / ε) ≤ d →
        cv * d ≤ m ∧ IsStrongCB cb (0.9 * d) ε := by
    intro d a ε
    by_cases hP : d₀ ≤ d ∧ 2 ≤ a ∧ 0 < ε ∧ ε < 1 / 2 ∧
        C * Real.logb 2 a * Real.logb 2 (d * a / ε) ≤ d
    · obtain ⟨m, cb, hcb⟩ := hd d hP.1 a ε hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2
      exact ⟨m, cb, fun _ _ _ _ _ => hcb⟩
    · exact ⟨0, fun _ _ _ _ => false, fun h1 h2 h3 h4 h5 => absurd ⟨h1, h2, h3, h4, h5⟩ hP⟩
  choose len cb hspec using this
  exact ⟨⟨d₀, len, cb, fun d hd' a ε ha h0 h1 h2 => hspec d a ε hd' ha h0 h1 h2⟩⟩

end Explicit

end Cnmc
