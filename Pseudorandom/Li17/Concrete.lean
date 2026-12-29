/-
# The concrete correlation breaker: tools

* naturality: the construction `coreOut` commutes with a change of the sample space, so its value
  at `ω` is a function of the inputs at `ω` (`coreOut_apply`): this defines the function `cbF` on
  bit strings;
* `seedCast`: a seed of another (equal) length; `IsSExt.of_large`: an extractor for more entropy
  than the source can have holds for any function;
* fibres of the two halves of a bijection with a product; min-entropy of the two slices of a source;
* `treeErr_le`: the error of the tree is at most `9^j` times the sum of its three inputs.
-/
import Pseudorandom.Li17.Ext

open Finset

namespace Prob

section Natural

variable {Ω Ω' : Type} (φ : Ω' → Ω)

lemma chainS_comp {νZ νY σT ρT : Type} (sl : νZ → σT) (H : νY → σT → ρT) (BH : νZ → ρT → σT)
    (Z : Ω → νZ) (Y : Ω → νY) (j : ℕ) :
    chainS sl H BH (fun ω' => Z (φ ω')) (fun ω' => Y (φ ω')) j =
      fun ω' => chainS sl H BH Z Y j (φ ω') := by
  induction j with
  | zero => rfl
  | succ j ih => funext ω'; simp only [chainS]; rw [ih]

lemma chainR_comp {νZ νY σT ρT : Type} (sl : νZ → σT) (H : νY → σT → ρT) (BH : νZ → ρT → σT)
    (Z : Ω → νZ) (Y : Ω → νY) (j : ℕ) :
    chainR sl H BH (fun ω' => Z (φ ω')) (fun ω' => Y (φ ω')) j =
      fun ω' => chainR sl H BH Z Y j (φ ω') := by
  funext ω'; simp only [chainR]; rw [chainS_comp]

lemma chainR_comp' {νZ νY σT ρT : Type} (sl : νZ → σT) (H : νY → σT → ρT) (BH : νZ → ρT → σT)
    (Z : Ω → νZ) (Y : Ω → νY) :
    chainR sl H BH (fun ω' => Z (φ ω')) (fun ω' => Y (φ ω')) =
      fun j ω' => chainR sl H BH Z Y j (φ ω') := by
  funext j; exact chainR_comp φ sl H BH Z Y j

lemma rows_comp {νV σ1 ρN νO νT νR νS : Type} (sl : νV → σ1) (Ew : νR → σ1 → ρN)
    (Eq : νV → ρN → νO) (Er : νR → νO → νT) (Es : νS → νT → νV) (V0 : ℕ → Ω → νV)
    (R : ℕ → Ω → νR) (S : ℕ → Ω → νS) (j : ℕ) :
    ∀ i, rows sl Ew Eq Er Es (fun i ω' => V0 i (φ ω')) (fun k ω' => R k (φ ω'))
      (fun k ω' => S k (φ ω')) j i = fun ω' => rows sl Ew Eq Er Es V0 R S j i (φ ω') := by
  induction j with
  | zero => intro i; rfl
  | succ j ih => intro i; funext ω'; simp only [rows]; rw [ih, ih]

lemma grow_comp {νR νS : Type} (τA τB : ℕ → Type) (ER : ∀ j, νR → τA j → τB j)
    (ES : ∀ j, νS → τB j → τA (j + 1)) (W0 : Ω → τA 0) (Rs : Ω → νR) (Ss : Ω → νS) (j : ℕ) :
    grow τA τB ER ES (fun ω' => W0 (φ ω')) (fun ω' => Rs (φ ω')) (fun ω' => Ss (φ ω')) j =
      fun ω' => grow τA τB ER ES W0 Rs Ss j (φ ω') := by
  induction j with
  | zero => rfl
  | succ j ih => funext ω'; simp only [grow]; rw [ih]

variable {νX1 νX2 νY1 νY2 νZ νZc νZs σR σS νRs νSs νOut σ1 ρN νO νT : Type}

lemma coreOut_comp (zf : νX1 → νY1 → νZ) (pc : νZ → νZc) (ps : νZ → νZs)
    {nR nS : ℕ} (slR : νZc → σR) (HR : νY2 → σR → BS nR) (BHR : νZc → BS nR → σR)
    (slS : νZc → σS) (HS : νX2 → σS → BS nS) (BHS : νZc → BS nS → σS)
    (HsR : νY2 → νZs → νRs) (HsS : νX2 → νZs → νSs)
    (u ℓ : ℕ) {aL bL : ℕ → ℕ} (sl : BS (aL 0) → σ1) (Ew : BS nR → σ1 → ρN)
    (Eq : BS (aL 0) → ρN → νO) (Er : BS nR → νO → νT) (Es : BS nS → νT → BS (aL 0))
    (ER : ∀ j, νRs → BS (aL j) → BS (bL j)) (ES : ∀ j, νSs → BS (bL j) → BS (aL (j + 1)))
    (J : ℕ) (pre : BS (aL (J + 1)) → νOut)
    (X1 : Ω → νX1) (X2 : Ω → νX2) (Y1 : Ω → νY1) (Y2 : Ω → νY2) (adv : ℕ → Bool) :
    coreOut zf pc ps slR HR BHR slS HS BHS HsR HsS u ℓ sl Ew Eq Er Es ER ES J pre
      (fun ω' => X1 (φ ω')) (fun ω' => X2 (φ ω')) (fun ω' => Y1 (φ ω')) (fun ω' => Y2 (φ ω'))
      adv = fun ω' => coreOut zf pc ps slR HR BHR slS HS BHS HsR HsS u ℓ sl Ew Eq Er Es ER ES J
        pre X1 X2 Y1 Y2 adv (φ ω') := by
  funext ω'
  unfold coreOut
  rw [chainR_comp' φ slS HS BHS (fun ω => pc (zf (X1 ω) (Y1 ω))) X2,
    chainR_comp' φ slR HR BHR (fun ω => pc (zf (X1 ω) (Y1 ω))) Y2]
  rw [rows_comp φ sl Ew Eq Er Es (fun i ω => acbBits 1 1 u (aL 0) nS nR
        (chainR slS HS BHS (fun ω => pc (zf (X1 ω) (Y1 ω))) X2 0 ω)
        (chainR slR HR BHR (fun ω => pc (zf (X1 ω) (Y1 ω))) Y2 0 ω) (bit1 (adv i)))
      (chainR slR HR BHR (fun ω => pc (zf (X1 ω) (Y1 ω))) Y2)
      (chainR slS HS BHS (fun ω => pc (zf (X1 ω) (Y1 ω))) X2)]
  rw [grow_comp φ (fun j => BS (aL j)) (fun j => BS (bL j)) ER ES _
    (fun ω => HsR (Y2 ω) (ps (zf (X1 ω) (Y1 ω)))) (fun ω => HsS (X2 ω) (ps (zf (X1 ω) (Y1 ω))))]

/-- The construction on single inputs. -/
noncomputable def cbF (zf : νX1 → νY1 → νZ) (pc : νZ → νZc) (ps : νZ → νZs)
    {nR nS : ℕ} (slR : νZc → σR) (HR : νY2 → σR → BS nR) (BHR : νZc → BS nR → σR)
    (slS : νZc → σS) (HS : νX2 → σS → BS nS) (BHS : νZc → BS nS → σS)
    (HsR : νY2 → νZs → νRs) (HsS : νX2 → νZs → νSs)
    (u ℓ : ℕ) {aL bL : ℕ → ℕ} (sl : BS (aL 0) → σ1) (Ew : BS nR → σ1 → ρN)
    (Eq : BS (aL 0) → ρN → νO) (Er : BS nR → νO → νT) (Es : BS nS → νT → BS (aL 0))
    (ER : ∀ j, νRs → BS (aL j) → BS (bL j)) (ES : ∀ j, νSs → BS (bL j) → BS (aL (j + 1)))
    (J : ℕ) (pre : BS (aL (J + 1)) → νOut)
    (x1 : νX1) (x2 : νX2) (y1 : νY1) (y2 : νY2) (adv : ℕ → Bool) : νOut :=
  coreOut zf pc ps slR HR BHR slS HS BHS HsR HsS u ℓ sl Ew Eq Er Es ER ES J pre
    (fun _ : Unit => x1) (fun _ => x2) (fun _ => y1) (fun _ => y2) adv ()

lemma coreOut_apply (zf : νX1 → νY1 → νZ) (pc : νZ → νZc) (ps : νZ → νZs)
    {nR nS : ℕ} (slR : νZc → σR) (HR : νY2 → σR → BS nR) (BHR : νZc → BS nR → σR)
    (slS : νZc → σS) (HS : νX2 → σS → BS nS) (BHS : νZc → BS nS → σS)
    (HsR : νY2 → νZs → νRs) (HsS : νX2 → νZs → νSs)
    (u ℓ : ℕ) {aL bL : ℕ → ℕ} (sl : BS (aL 0) → σ1) (Ew : BS nR → σ1 → ρN)
    (Eq : BS (aL 0) → ρN → νO) (Er : BS nR → νO → νT) (Es : BS nS → νT → BS (aL 0))
    (ER : ∀ j, νRs → BS (aL j) → BS (bL j)) (ES : ∀ j, νSs → BS (bL j) → BS (aL (j + 1)))
    (J : ℕ) (pre : BS (aL (J + 1)) → νOut)
    (X1 : Ω → νX1) (X2 : Ω → νX2) (Y1 : Ω → νY1) (Y2 : Ω → νY2) (adv : ℕ → Bool) (ω : Ω) :
    coreOut zf pc ps slR HR BHR slS HS BHS HsR HsS u ℓ sl Ew Eq Er Es ER ES J pre X1 X2 Y1 Y2 adv ω
      = cbF zf pc ps slR HR BHR slS HS BHS HsR HsS u ℓ sl Ew Eq Er Es ER ES J pre
        (X1 ω) (X2 ω) (Y1 ω) (Y2 ω) adv := by
  unfold cbF
  rw [coreOut_comp (fun _ : Unit => ω)]

end Natural

section Tools

/-- A seed of an equal length. -/
def seedCast {n n' : ℕ} (h : n = n') (s : BS n') : BS n := fun i => s (Fin.cast h i)

lemma IsSExt.seedCast {β ρ : Type} [Fintype β] [DecidableEq β] [Fintype ρ] [DecidableEq ρ]
    {n n' : ℕ} (h : n = n') {E : β → BS n → ρ} {k ε : ℝ} (hE : IsSExt E k ε) :
    IsSExt (fun x s => E x (Prob.seedCast h s)) k ε := by
  subst h; exact hE

/-- No distribution on `β` has min-entropy more than `log |β|`. -/
lemma IsSExt.of_large {β σ ρ : Type} [Fintype β] [DecidableEq β] [Fintype σ] [Fintype ρ]
    [DecidableEq ρ] (E : β → σ → ρ) {k : ℝ} (ε : ℝ) (hk : (Fintype.card β : ℝ) < 2 ^ k) :
    IsSExt E k ε := by
  intro PX _ h1 h2
  exfalso
  have : ∑ x, PX x ≤ ∑ _x : β, (2 : ℝ) ^ (-k) := sum_le_sum fun x _ => h2 x
  rw [h1, sum_const, card_univ, nsmul_eq_mul, Real.rpow_neg (by norm_num)] at this
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h2k, one_mul] at this
  linarith

lemma fst_fibre {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β]
    (e : α ≃ β × γ) (b : β) :
    ((univ.filter fun v => (e v).1 = b).card : ℝ) * Fintype.card β = Fintype.card α := by
  have : (univ.filter fun v => (e v).1 = b).card = (univ.filter fun w : β × γ => w.1 = b).card := by
    simp only [Finset.card_filter]
    exact Fintype.sum_equiv e _ _ fun w => rfl
  rw [this, show (univ.filter fun w : β × γ => w.1 = b) = {b} ×ˢ univ from by
    ext w; simp [Prod.ext_iff, eq_comm], Finset.card_product, Finset.card_singleton,
    Finset.card_univ, Fintype.card_congr e, Fintype.card_prod]
  push_cast; ring

lemma snd_fibre {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (e : α ≃ β × γ) (c : γ) :
    ((univ.filter fun v => (e v).2 = c).card : ℝ) * Fintype.card γ = Fintype.card α := by
  have : (univ.filter fun v => (e v).2 = c).card = (univ.filter fun w : β × γ => w.2 = c).card := by
    simp only [Finset.card_filter]
    exact Fintype.sum_equiv e _ _ fun w => rfl
  rw [this, show (univ.filter fun w : β × γ => w.2 = c) = univ ×ˢ {c} from by
    ext w; simp [Prod.ext_iff, eq_comm], Finset.card_product, Finset.card_singleton,
    Finset.card_univ, Fintype.card_congr e, Fintype.card_prod]
  push_cast; ring

variable {Ω : Type} [Fintype Ω]

/-- The first slice of a source: `H∞(X₁) ≥ H∞(X) - |x₂|`. -/
lemma minEnt_slice1 {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {n a b : ℕ} (e : BS n ≃ BS a × BS b)
    {X : Ω → BS n} {k : ℝ} (hX : MinEnt P X k) : MinEnt P (fun ω => (e (X ω)).1) (k - b) := by
  have h2 : MinEnt P (fun ω => ((e (X ω)).2, (e (X ω)).1)) k :=
    minEnt_of_det hP (fun p => e.symm (p.2, p.1)) (fun ω => by simp) hX
  exact minEnt_snd_of_pair hP (le_of_eq (card_BS b)) h2

/-- The second slice of a source given the first and another variable `W`:
`H̃∞(X₂ | X₁, W) ≥ H∞(X) - |x₁| - log |W|`. -/
lemma condMinEnt_slice2 {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {n a b : ℕ} (e : BS n ≃ BS a × BS b)
    {γ : Type} [Fintype γ] [DecidableEq γ] {X : Ω → BS n} (W : Ω → γ) {k c : ℝ}
    (hW : (Fintype.card γ : ℝ) ≤ 2 ^ c) (hX : MinEnt P X k) :
    CondMinEnt P (fun ω => (e (X ω)).2) (fun ω => ((e (X ω)).1, W ω)) (k - a - c) := by
  have h2 : MinEnt P (fun ω => ((e (X ω)).2, (e (X ω)).1)) k :=
    minEnt_of_det hP (fun p => e.symm (p.2, p.1)) (fun ω => by simp) hX
  have h3 := condMinEnt_of_minEnt_pair hP (le_of_eq (card_BS a)) h2
  exact condMinEnt_pair hP W hW h3

/-- The tree's error grows at most by the factor `9` per level. -/
lemma treeErr_le {E0 c δ : ℝ} (hE : 0 ≤ E0) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (j : ℕ) :
    treeErr E0 c δ j ≤ 9 ^ j * (E0 + c + 6 * δ) := by
  have key : treeErr E0 c δ j + (c + 6 * δ) / 8 ≤ 9 ^ j * (E0 + (c + 6 * δ) / 8) := by
    induction j with
    | zero => simp only [treeErr, pow_zero, one_mul]; linarith
    | succ j ih => simp only [treeErr, pow_succ]; nlinarith
  have h1 : (1 : ℝ) ≤ 9 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

end Tools

end Prob
