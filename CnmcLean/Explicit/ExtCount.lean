/-
# Pre-images of the modified extractor, bit strings and truncation (Theorem C.28(ii))
-/
import CnmcLean.Explicit.ModExt
import CnmcLean.Explicit.Encoder

open Finset

namespace Cnmc

namespace Explicit

section Count

variable {L K B3 B4 B5 A V R O : Type*} [Field L] [Fintype L] [DecidableEq L]
  [Field K] [Fintype K] [DecidableEq K] [Fintype B3] [DecidableEq B3] [Fintype B4] [DecidableEq B4]
  [Fintype B5] [DecidableEq B5] [Fintype O] [DecidableEq O] {Dm : ℕ}

/-- Replace the free coefficient `u₀`. -/
def setX0 (u : Inp L B3 B4 K B5) (c : K) : Inp L B3 B4 K B5 := (u.1, u.2.1, u.2.2.1, c, u.2.2.2.2)

omit [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] [Fintype B3] [DecidableEq B3]
  [Fintype B4] [DecidableEq B4] [Fintype B5] [DecidableEq B5] in
lemma tailP_setX0 (ι2 : B3 × B4 × B5 → Fin Dm → K) (u : Inp L B3 B4 K B5) (c z : K) :
    tailP ι2 (setX0 u c) z = tailP ι2 u z := rfl

/-- The change of variables `x₀ ↦ P_x(z)`, `y₀ ↦ P_y(z)` of Theorem C.28(ii). -/
def sigmaE (π : L →+ K) (ι2 : B3 × B4 × B5 → Fin Dm → K) :
    Inp L B3 B4 K B5 × Inp L B3 B4 K B5 ≃ Inp L B3 B4 K B5 × Inp L B3 B4 K B5 where
  toFun xy := (setX0 xy.1 (polP ι2 xy.1 (π (xy.1.1 * xy.2.1))),
    setX0 xy.2 (polP ι2 xy.2 (π (xy.1.1 * xy.2.1))))
  invFun xy := (setX0 xy.1 (xy.1.2.2.2.1 - tailP ι2 xy.1 (π (xy.1.1 * xy.2.1))),
    setX0 xy.2 (xy.2.2.2.2.1 - tailP ι2 xy.2 (π (xy.1.1 * xy.2.1))))
  left_inv xy := by
    obtain ⟨⟨a, b, c, d, e⟩, ⟨a', b', c', d', e'⟩⟩ := xy
    simp only [setX0, polP, tailP, rest, add_sub_cancel_right]
  right_inv xy := by
    obtain ⟨⟨a, b, c, d, e⟩, ⟨a', b', c', d', e'⟩⟩ := xy
    simp only [setX0, polP, tailP, rest, sub_add_cancel]

/-- The extractor after the change of variables. -/
def extS {A V R : Type*} (eA : L × L × K × K → A) (cb : B3 → B3 → A → V) (E : B4 → R → O)
    (pre : V → R) (xy : Inp L B3 B4 K B5 × Inp L B3 B4 K B5) : O :=
  E xy.2.2.2.1 (pre (cb xy.1.2.1 xy.2.2.1 (eA (xy.1.1, xy.2.1, xy.1.2.2.2.1, xy.2.2.2.2.1))))

lemma extT_eq {A V R : Type*} (π : L →+ K) (ι2 : B3 × B4 × B5 → Fin Dm → K)
    (eA : L × L × K × K → A) (cb : B3 → B3 → A → V) (E : B4 → R → O) (pre : V → R)
    (x y : Inp L B3 B4 K B5) :
    extT π ι2 eA cb E pre x y = extS eA cb E pre (sigmaE π ι2 (x, y)) := rfl

/-- Moving `y₄` to the front. -/
def frontB4 : Inp L B3 B4 K B5 ≃ B4 × (L × B3 × K × B5) where
  toFun u := (u.2.2.1, (u.1, u.2.1, u.2.2.2.1, u.2.2.2.2))
  invFun v := (v.2.1, v.2.2.1, v.1, v.2.2.2.1, v.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The map `Φ(x, y) = (x₁, x̃₂, x₃, y₁, ỹ₂, y₃)` of Definition C.27, on structured inputs. -/
def PhiT (π : L →+ K) (ι2 : B3 × B4 × B5 → Fin Dm → K) (x y : Inp L B3 B4 K B5) :
    (L × K × B3) × (L × K × B3) :=
  ((x.1, polP ι2 x (π (x.1 * y.1)), x.2.1), (y.1, polP ι2 y (π (x.1 * y.1)), y.2.1))

/-- Theorem C.28(ii), on structured inputs: for every value `φ` of `Φ` and every output `w` there
are `|B₄|² |B₅|² / |O|` pairs. (C1) and (C2) have exactly one solution `x₀`, `y₀`, by the change of
variables `sigmaE`, and (C3) has `|B₄| / |O|` solutions `y₄`. -/
theorem extT_count {A V R : Type*} (π : L →+ K) (ι2 : B3 × B4 × B5 → Fin Dm → K)
    (eA : L × L × K × K → A) (cb : B3 → B3 → A → V) (E : B4 → R → O) (pre : V → R)
    (hE : ∀ r o, (univ.filter fun b => E b r = o).card * Fintype.card O = Fintype.card B4)
    (φ : (L × K × B3) × (L × K × B3)) (w : O) :
    (univ.filter fun xy : Inp L B3 B4 K B5 × Inp L B3 B4 K B5 =>
      PhiT π ι2 xy.1 xy.2 = φ ∧ extT π ι2 eA cb E pre xy.1 xy.2 = w).card * Fintype.card O =
      Fintype.card B4 ^ 2 * Fintype.card B5 ^ 2 := by
  obtain ⟨⟨x1, xt, x3⟩, y1, yt, y3⟩ := φ
  set r0 := pre (cb x3 y3 (eA (x1, y1, xt, yt))) with hr0
  let J : (B4 × B5) × (B4 × B5) → Inp L B3 B4 K B5 × Inp L B3 B4 K B5 := fun p =>
    (sigmaE π ι2).symm ((x1, x3, p.1.1, xt, p.1.2), (y1, y3, p.2.1, yt, p.2.2))
  have hPhi : ∀ xy : Inp L B3 B4 K B5 × Inp L B3 B4 K B5, PhiT π ι2 xy.1 xy.2 =
      (((sigmaE π ι2 xy).1.1, (sigmaE π ι2 xy).1.2.2.2.1, (sigmaE π ι2 xy).1.2.1),
        (sigmaE π ι2 xy).2.1, (sigmaE π ι2 xy).2.2.2.2.1, (sigmaE π ι2 xy).2.2.1) :=
    fun _ => rfl
  have h1 : (univ.filter fun xy : Inp L B3 B4 K B5 × Inp L B3 B4 K B5 =>
      PhiT π ι2 xy.1 xy.2 = ((x1, xt, x3), y1, yt, y3) ∧
        extT π ι2 eA cb E pre xy.1 xy.2 = w).card =
      ((univ : Finset (B4 × B5)) ×ˢ ((univ.filter fun b => E b r0 = w) ×ˢ
        (univ : Finset B5))).card := by
    symm
    refine Finset.card_bij (fun p _ => J p) ?_ ?_ ?_
    · rintro ⟨⟨x4, x5⟩, y4, y5⟩ hp
      have hw := (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_product.1 hp).2).1).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hPhi]; simp only [J, Equiv.apply_symm_apply]
      · rw [extT_eq, Prod.mk.eta]; simp only [J, Equiv.apply_symm_apply]; exact hw
    · rintro ⟨⟨x4, x5⟩, y4, y5⟩ _ ⟨⟨x4', x5'⟩, y4', y5'⟩ _ h
      have := (sigmaE π ι2).symm.injective h
      simp only [Prod.mk.injEq, true_and] at this ⊢
      tauto
    · intro xy hxy
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hxy
      rw [hPhi] at h1
      rw [extT_eq, Prod.mk.eta] at h2
      obtain ⟨⟨⟨a1, a3, a4, a0, a5⟩, ⟨b1, b3, b4, b0, b5⟩⟩, hσ⟩ : ∃ s, s = sigmaE π ι2 xy := ⟨_, rfl⟩
      rw [← hσ] at h1 h2
      simp only [Prod.mk.injEq] at h1
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h1
      refine ⟨((a4, a5), (b4, b5)), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true, Finset.mem_filter]
        exact h2
      · simp only [J]; rw [hσ, Equiv.symm_apply_apply]
  rw [h1, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
    Fintype.card_prod]
  have := hE r0 w
  calc _ = Fintype.card B4 * Fintype.card B5 *
        (((univ.filter fun b => E b r0 = w).card * Fintype.card O) * Fintype.card B5) := by ring
    _ = _ := by rw [this]; ring

end Count

section Transfer

variable {Q Q' O O' : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
  [Fintype O] [DecidableEq O] [Fintype O'] [DecidableEq O']

/-- The sum in Definition 2.6, through `devTerm`. -/
lemma nm_sum_eq (Ext : Q → Q → O) (X Y : FinDist Q) (g h : Q → Q) (a b : O) :
    pr2 X Y (fun x y => Ext x y = a ∧ Ext (g x) (h y) = b) -
      1 / (Fintype.card O : ℝ) * pr2 X Y (fun x y => Ext (g x) (h y) = b) =
      ∑ x, ∑ y, X.prob x * Y.prob y * devTerm (Ext x y) (Ext (g x) (h y)) a b := by
  simp only [pr2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [devTerm]
  by_cases h1 : Ext x y = a <;> by_cases h2 : Ext (g x) (h y) = b <;> simp [h1, h2] <;> ring

lemma isNMExt_iff (Ext : Q → Q → O) (k ε : ℝ) :
    IsNMExt Ext k ε ↔ ∀ X Y : FinDist Q, HasMinEntropy X k → HasMinEntropy Y k →
      ∀ g h : Q → Q, ((∀ x, g x ≠ x) ∨ (∀ y, h y ≠ y)) →
        (1 / 2) * ∑ a, ∑ b, |∑ x, ∑ y, X.prob x * Y.prob y *
          devTerm (Ext x y) (Ext (g x) (h y)) a b| ≤ ε := by
  simp only [IsNMExt, nm_sum_eq]

/-- Push a distribution along an equivalence. -/
noncomputable def FinDist.push (e : Q' ≃ Q) (X : FinDist Q') : FinDist Q where
  prob q := X.prob (e.symm q)
  nonneg q := X.nonneg _
  sum_one := by rw [Equiv.sum_comp e.symm X.prob]; exact X.sum_one

/-- Non-malleability does not depend on the names of the inputs. -/
lemma IsNMExt.comp_equiv {Ext : Q → Q → O} {k ε : ℝ} (hE : IsNMExt Ext k ε) (e : Q' ≃ Q) :
    IsNMExt (fun x y => Ext (e x) (e y)) k ε := by
  rw [isNMExt_iff] at hE ⊢
  intro X Y hX hY g h hgh
  have := hE (FinDist.push e X) (FinDist.push e Y) (fun q => hX _) (fun q => hY _)
    (fun q => e (g (e.symm q))) (fun q => e (h (e.symm q))) (by
      rcases hgh with hg | hh
      · left; intro q hq
        exact hg (e.symm q) (e.injective (by rw [hq, Equiv.apply_symm_apply]))
      · right; intro q hq
        exact hh (e.symm q) (e.injective (by rw [hq, Equiv.apply_symm_apply])))
  refine le_trans (le_of_eq ?_) this
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [FinDist.push]

/-- Truncation does not increase the statistical distance (Lemma A.1(a)): if `E` is a strong
seeded extractor, then so is `τ ∘ E`, for any map `τ` with fibres of equal size. -/
lemma IsSeededExt.comp_trunc {B R : Type*} [Fintype B] [DecidableEq B] [Fintype R]
    {E : B → R → O} {k ε : ℝ} (hE : IsSeededExt E k ε) (τ : O → O')
    (hτ : ∀ o', (univ.filter fun o => τ o = o').card * Fintype.card O' = Fintype.card O)
    (hO : 0 < Fintype.card O) : IsSeededExt (fun b r => τ (E b r)) k ε := by
  intro X hX
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by norm_num))
    (hE X hX)
  have hO0 : (0 : ℝ) < Fintype.card O := by exact_mod_cast hO
  have hO' : (0 : ℝ) < Fintype.card O' := by
    obtain ⟨o⟩ := Fintype.card_pos_iff.1 hO
    exact_mod_cast Fintype.card_pos_iff.2 ⟨τ o⟩
  set T : O → ℝ := fun o =>
    (∑ x, if E x r = o then X.prob x * (1 / (Fintype.card R : ℝ)) else 0) -
      1 / (Fintype.card O : ℝ) * (1 / (Fintype.card R : ℝ)) with hT
  have e1 : ∀ o', (∑ x, if τ (E x r) = o' then X.prob x * (1 / (Fintype.card R : ℝ)) else 0) -
      1 / (Fintype.card O' : ℝ) * (1 / (Fintype.card R : ℝ)) =
      ∑ o ∈ univ.filter (fun o => τ o = o'), T o := by
    intro o'
    have hc : ((univ.filter fun o => τ o = o').card : ℝ) = Fintype.card O / Fintype.card O' := by
      rw [eq_div_iff hO'.ne']; exact_mod_cast hτ o'
    simp only [hT]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    · field_simp
  calc _ = ∑ o', |∑ o ∈ univ.filter (fun o => τ o = o'), T o| :=
        Finset.sum_congr rfl fun o' _ => by rw [e1]
    _ ≤ ∑ o', ∑ o ∈ univ.filter (fun o => τ o = o'), |T o| :=
        Finset.sum_le_sum fun o' _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ o, |T o| := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

end Transfer

section Bits

/-- `{0,1}^{a+b} ≃ {0,1}^a × {0,1}^b`, splitting after the first `a` bits. -/
def splitBits {n : ℕ} (a b : ℕ) (h : n = a + b) : Bits n ≃ Bits a × Bits b :=
  (Equiv.arrowCongr ((finCongr h).trans finSumFinEquiv.symm) (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

lemma splitBits_fst {n a b : ℕ} (h : n = a + b) (x : Bits n) (i : Fin a) :
    (splitBits a b h x).1 i = x ⟨i, by omega⟩ := by
  simp only [splitBits, Equiv.trans_apply, Equiv.sumArrowEquivProdArrow_apply_fst,
    Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, finSumFinEquiv_apply_left]
  congr 1

/-- The first `d` bits of `v` (padded with `false` if `d > m`). -/
def prefixBits {m d : ℕ} (v : Bits m) : Bits d := fun i => if h : i.val < m then v ⟨i.val, h⟩ else false

lemma prefixBits_eq {n a b : ℕ} (h : n = a + b) (w : Bits n) :
    (prefixBits w : Bits a) = (splitBits a b h w).1 := by
  funext i
  rw [splitBits_fst, prefixBits, dif_pos (by omega)]

/-- The fibres of the truncation to the first `a` bits. -/
lemma card_trunc_fiber {n a b : ℕ} (h : n = a + b) (z : Bits a) :
    (univ.filter fun w : Bits n => (splitBits a b h w).1 = z).card * 2 ^ a = 2 ^ n := by
  have : (univ.filter fun w : Bits n => (splitBits a b h w).1 = z).card =
      (univ.filter fun v : Bits a × Bits b => v.1 = z).card := by
    simp only [Finset.card_filter]
    exact Fintype.sum_equiv (splitBits a b h) _ _ fun w => rfl
  rw [this, show (univ.filter fun v : Bits a × Bits b => v.1 = z) = {z} ×ˢ univ from by
    ext v; simp [Prod.ext_iff, eq_comm], Finset.card_product, Finset.card_singleton, Finset.card_univ]
  simp [Bits, Fintype.card_fun, h, pow_add, mul_comm]

end Bits

end Explicit

end Cnmc
