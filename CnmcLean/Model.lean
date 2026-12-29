/-
# Codes with one alphabet, given by their decoder (standing assumptions of Section 3)

In Section 3 all the states have the same alphabet `Σ` (Lean: `Q`). The code is given by its decoder
`Dec : Σ^t → ℳ ∪ {⊥}`, and `Enc(μ)` is a uniformly random element of `Γ_μ = Dec⁻¹(μ)`. This encoder
is defined if every `Γ_μ` is nonempty, which is part of the conclusions of the lifting lemma and
of the criterion.
-/
import CnmcLean.SD

open Finset

namespace Cnmc

/-- `Σ^t`. -/
abbrev Word (t : ℕ) (Q : Type*) := Fin t → Q

/-- The set `F_t` of the split-state tampering functions `f = (f_1, …, f_t)`, `f_i : Σ → Σ`. -/
abbrev Tamper (t : ℕ) (Q : Type*) := Fin t → Q → Q

/-- `f(γ) := (f_1(γ_1), …, f_t(γ_t))`. -/
def Tamper.apply {t : ℕ} {Q : Type*} (f : Tamper t Q) (c : Word t Q) : Word t Q :=
  fun i => f i (c i)

/-- A decoder `Dec : Σ^t → ℳ ∪ {⊥}`; `none` stands for `⊥`. -/
structure Decoder (t : ℕ) (Q M : Type) where
  dec : Word t Q → Option M

namespace Decoder

variable {t : ℕ} {Q M : Type} [Fintype Q] [DecidableEq Q] [DecidableEq M] (C : Decoder t Q M)

/-- `Γ_μ`. -/
def cls (m : M) : Finset (Word t Q) := univ.filter (fun c => C.dec c = some m)

omit [DecidableEq Q] [DecidableEq M] in
/-- `Γ`, the valid codewords. -/
def valid : Finset (Word t Q) := univ.filter (fun c => (C.dec c).isSome)

omit [DecidableEq Q] in
@[simp] lemma mem_cls {m : M} {c : Word t Q} : c ∈ C.cls m ↔ C.dec c = some m := by simp [cls]

omit [DecidableEq Q] [DecidableEq M] in
lemma mem_valid {c : Word t Q} : c ∈ C.valid ↔ ∃ m, C.dec c = some m := by
  simp [valid, Option.isSome_iff_exists]

omit [DecidableEq Q] [DecidableEq M] in
lemma notMem_valid {c : Word t Q} : c ∉ C.valid ↔ C.dec c = none := by simp [valid]

omit [DecidableEq Q] in
lemma cls_subset (m : M) : C.cls m ⊆ C.valid := fun _ hc =>
  C.mem_valid.2 ⟨m, C.mem_cls.1 hc⟩

omit [DecidableEq Q] in
/-- The code with decoder `Dec`, whose encoder outputs a uniformly random element of `Γ_μ`. -/
noncomputable def code (h : ∀ m, (C.cls m).Nonempty) : Paper.Code (fun _ : Fin t => Q) M where
  Enc m := Paper.unif (C.cls m) (h m)
  Dec := C.dec
  correct m := by
    change (Paper.unif (C.cls m) (h m)).map C.dec = PMF.pure (some m)
    have : (Paper.unif (C.cls m) (h m)).bind (fun c => PMF.pure (C.dec c)) =
        (Paper.unif (C.cls m) (h m)).bind (fun _ => PMF.pure (some m)) := by
      ext b
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun c => ?_
      by_cases hc : c ∈ C.cls m
      · rw [C.mem_cls.1 hc]
      · simp [Paper.unif_apply, hc]
    rw [PMF.bind_const] at this
    exact this

end Decoder

end Cnmc
