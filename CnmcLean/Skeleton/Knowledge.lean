/-
# Boxes, weights and cells (Section 3.1)
-/
import CnmcLean.Model

open Finset

namespace Cnmc

/-- The box `X_1 × ⋯ × X_t`. -/
abbrev box {t : ℕ} {Q : Type*} [DecidableEq Q] (X : Fin t → Finset Q) : Finset (Word t Q) :=
  Fintype.piFinset X

section CellBoxes

variable {t : ℕ} {Q : Type*} [DecidableEq Q]

lemma mem_box_filter (B : Fin t → Finset Q) (P : Fin t → Q → Prop) [∀ i, DecidablePred (P i)]
    (c : Word t Q) :
    c ∈ box (fun i => (B i).filter (P i)) ↔ c ∈ box B ∧ ∀ i, P i (c i) := by
  simp only [Fintype.mem_piFinset, Finset.mem_filter]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

/-! ### Cells (Definition 3.2) -/

variable (B : Fin t → Finset Q) (f : Tamper t Q)

/-- `B^same_i := {y ∈ B_i : f_i(y) = y}`. -/
def fixSide (i : Fin t) : Finset Q := (B i).filter (fun y => f i y = y)

/-- `B^x_i := {y ∈ B_i : f_i(y) = x}`. -/
def preSide (i : Fin t) (x : Q) : Finset Q := (B i).filter (fun y => f i y = x)

/-- The cell box `B^same := B^same_1 × ⋯ × B^same_t`. -/
abbrev cbSame : Finset (Word t Q) := box (fixSide B f)

/-- The cell box `B^{γ̃} := B^{γ̃_1}_1 × ⋯ × B^{γ̃_t}_t`. -/
abbrev cbTo (w : Word t Q) : Finset (Word t Q) := box (fun i => preSide B f i (w i))

variable {B f}

lemma mem_cbSame {c : Word t Q} : c ∈ cbSame B f ↔ c ∈ box B ∧ f.apply c = c := by
  rw [cbSame, show fixSide B f = fun i => (B i).filter (fun y => f i y = y) from rfl,
    mem_box_filter, funext_iff]
  rfl

lemma mem_cbTo {c w : Word t Q} : c ∈ cbTo B f w ↔ c ∈ box B ∧ f.apply c = w := by
  rw [cbTo, show (fun i => preSide B f i (w i)) = fun i => (B i).filter (fun y => f i y = w i)
    from rfl, mem_box_filter, funext_iff]
  rfl

lemma fixSide_subset (i : Fin t) : fixSide B f i ⊆ B i := Finset.filter_subset _ _

lemma preSide_subset (i : Fin t) (x : Q) : preSide B f i x ⊆ B i := Finset.filter_subset _ _

/-- Lemma 3.3(b): the sets `B^x_i`, `x ∈ Σ`, are pairwise disjoint subsets of `B_i`, and
`B^same_i ∩ B^x_i ⊆ {x}`. -/
theorem cellSides (B : Fin t → Finset Q) (f : Tamper t Q) (i : Fin t) :
    (∀ x y, x ≠ y → Disjoint (preSide B f i x) (preSide B f i y)) ∧
      (∀ x, preSide B f i x ⊆ B i) ∧ (∀ x, fixSide B f i ∩ preSide B f i x ⊆ {x}) := by
  refine ⟨fun x y hxy => ?_, fun x => Finset.filter_subset _ _, fun x => ?_⟩
  · rw [Finset.disjoint_left]
    intro z hx hy
    exact hxy (((Finset.mem_filter.1 hx).2).symm.trans (Finset.mem_filter.1 hy).2)
  · intro z hz
    obtain ⟨hF, hD⟩ := Finset.mem_inter.1 hz
    rw [Finset.mem_singleton, ← (Finset.mem_filter.1 hD).2, (Finset.mem_filter.1 hF).2]

end CellBoxes

namespace Decoder

variable {t : ℕ} {Q M : Type} [Fintype Q] [DecidableEq Q] [DecidableEq M] (C : Decoder t Q M)

/-- Definition 3.1: the weight `ω(X) = Pr[C ∈ X] = |Γ ∩ X|/|Γ|` of a set, for `C` uniform on `Γ`. -/
noncomputable def wt (X : Finset (Word t Q)) : ℝ := ((C.valid ∩ X).card : ℝ) / C.valid.card

/-- The self-destruct part `S^⊥ := {γ ∈ S : f(γ) ≠ γ, f(γ) ∉ Γ}`. -/
def cellBot (S : Finset (Word t Q)) (f : Tamper t Q) : Finset (Word t Q) :=
  S.filter (fun c => f.apply c ≠ c ∧ f.apply c ∉ C.valid)

/-- `|Y ∩ Γ_μ|`. -/
def labCount (Y : Finset (Word t Q)) (m : M) : ℕ := (Y.filter (fun c => C.dec c = some m)).card

/-- `SD(M|_{C ∈ Y}; U) = ½ ∑_μ ||Y ∩ Γ_μ|/|Y| − 1/|ℳ||`, for a nonempty `Y ⊆ Γ`. -/
noncomputable def empSD [Fintype M] (Y : Finset (Word t Q)) : ℝ :=
  (1 / 2) * ∑ m : M, |(C.labCount Y m : ℝ) / Y.card - 1 / (Fintype.card M : ℝ)|

end Decoder

/-- The function `g(x) = min{x, τ^{1-α} x^α}` of the lifting lemma. -/
noncomputable def gpot (τ α x : ℝ) : ℝ := min x (τ ^ (1 - α) * x ^ α)

/-- The conditions (H1) and (H2) of the lifting lemma, for every box `B ⊆ K` with `ω(B) ≥ τ` and
every `f`. In (H1), the events `C ∈ B^⊥` and `C ∈ Γ ∩ B^⊥` are the same, since `C ∈ Γ`. In (H2), the
sum over the surviving cells is written as a sum over `B^same` and all the `B^{γ̃} ∖ {γ̃}`,
`γ̃ ∈ Γ`: the cells of weight `0` contribute `g(0) = 0`. -/
structure LiftingHyps {t : ℕ} {Q M : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]
    (C : Decoder t Q M) (K : Fin t → Finset Q) (τ α ε θ : ℝ) : Prop where
  H1 : ∀ B : Fin t → Finset Q, (∀ i, B i ⊆ K i) → τ ≤ C.wt (box B) → ∀ f : Tamper t Q,
    C.wt (C.cellBot (box B) f) = 0 ∨
      C.wt (C.cellBot (box B) f) * C.empSD (C.valid ∩ C.cellBot (box B) f) ≤ ε * C.wt (box B)
  H2 : ∀ B : Fin t → Finset Q, (∀ i, B i ⊆ K i) → τ ≤ C.wt (box B) → ∀ f : Tamper t Q,
    gpot τ α (C.wt (cbSame B f)) + ∑ w ∈ C.valid, gpot τ α (C.wt ((cbTo B f w).erase w))
      ≤ τ ^ (1 - α) * C.wt (box B) ^ α + θ * C.wt (box B)

end Cnmc
