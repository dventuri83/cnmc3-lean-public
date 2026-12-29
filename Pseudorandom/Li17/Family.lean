/-
# The concrete correlation breaker of [Li17, Lemma 5.3] (variant)

The functions of `core_spec` for bit strings, with the parameters `U` (security), `ℓ` (advice
`2^ℓ`), `d` (source length) and `J` (growth stages); see `NOTES.md` for the lengths.
-/
import Pseudorandom.Li17.Concrete
import CnmcLean.Explicit.PaperLayout

open Finset Cnmc Cnmc.Explicit

namespace Prob

namespace L17

/-! ### Lengths -/

/-- `q = qb + 1 = ⌊3d/20⌋`: the field `𝔽_{2^q}`. -/
def qb (d : ℕ) : ℕ := 3 * d / 20 - 1
/-- `|x₁| = 2q`. -/
def L1 (d : ℕ) : ℕ := 2 * (qb d + 1)
/-- `|x₂| = d - 2q`. -/
def L2 (d : ℕ) : ℕ := d - L1 d
/-- The growth blocks: `⌊d/400⌋` bits. -/
def gm (d : ℕ) : ℕ := d / 400

def nR (U : ℕ) : ℕ := 7200000 * U
def mS (U : ℕ) : ℕ := 11000 * U
def nS (U : ℕ) : ℕ := 114 * mS U
/-- The blocks of `Zc`. -/
def mZ (U ℓ : ℕ) : ℕ := (ℓ + 1) * (10 * nR U + 10 * nS U + 40 * U)
def nZc (U ℓ : ℕ) : ℕ := 8 * mZ U ℓ
/-- The seed of `R♯, S♯`: `Zs` has `2(bH + 1)` bits. -/
def bH (U d : ℕ) : ℕ := 4 * gm d + 3 * U - 1
def nZs (U d : ℕ) : ℕ := 2 * (bH U d + 1)
def mz (U ℓ d : ℕ) : ℕ := nZc U ℓ + nZs U d

/-- Half of the row length at stage `j` of the growth. -/
def hA (U j : ℕ) : ℕ := 165 * U * 4 ^ j + 6 * U
def hB (U j : ℕ) : ℕ := 330 * U * 4 ^ j + 6 * U
def aL (U j : ℕ) : ℕ := 2 * hA U j
def bL (U j : ℕ) : ℕ := 2 * hB U j

/-! ### The functions -/

variable (U ℓ d J : ℕ)

noncomputable def zf : BS (L1 d) → BS (L1 d) → BS (mz U ℓ d) := ipZ (qb d) (mz U ℓ d)
def pc (z : BS (mz U ℓ d)) : BS (nZc U ℓ) := (splitBits (nZc U ℓ) (nZs U d) rfl z).1
def ps (z : BS (mz U ℓ d)) : BS (nZs U d) := (splitBits (nZc U ℓ) (nZs U d) rfl z).2

abbrev σR := BS (2 * (nR U + 3 * U - 1 + 1))
abbrev σS := BS (2 * (nS U + 3 * U - 1 + 1))

def slR (z : BS (nZc U ℓ)) : σR U := prefixBits z
noncomputable def HR : BS (L2 d) → σR U → BS (nR U) := linHash (L2 d) (nR U + 3 * U - 1) (nR U)
noncomputable def BHR (z : BS (nZc U ℓ)) (r : BS (nR U)) : σR U :=
  prefixBits (blockH 8 (mZ U ℓ) (nR U / 2 - 1) (nR U / 2 - 3 * U) z (prefixBits r))
def slS (z : BS (nZc U ℓ)) : σS U := prefixBits z
noncomputable def HS : BS (L2 d) → σS U → BS (nS U) := linHash (L2 d) (nS U + 3 * U - 1) (nS U)
noncomputable def BHS (z : BS (nZc U ℓ)) (r : BS (nS U)) : σS U :=
  prefixBits (blockH 8 (mZ U ℓ) (nS U / 2 - 1) (nS U / 2 - 3 * U) z (prefixBits r))

noncomputable def HsR : BS (L2 d) → BS (nZs U d) → BS (4 * gm d) := linHash (L2 d) (bH U d) (4 * gm d)
noncomputable def HsS : BS (L2 d) → BS (nZs U d) → BS (4 * gm d) := linHash (L2 d) (bH U d) (4 * gm d)

def sl (v : BS (aL U 0)) : BS (2 * (69 * U - 1 + 1)) := prefixBits v
noncomputable def Ew : BS (nR U) → BS (2 * (69 * U - 1 + 1)) → BS (2 * (33 * U - 1 + 1)) :=
  linHash (nR U) (69 * U - 1) (2 * (33 * U - 1 + 1))
noncomputable def Eq : BS (aL U 0) → BS (2 * (33 * U - 1 + 1)) → BS (2 * (15 * U - 1 + 1)) :=
  linHash (aL U 0) (33 * U - 1) (2 * (15 * U - 1 + 1))
noncomputable def Er : BS (nR U) → BS (2 * (15 * U - 1 + 1)) → BS (2 * (6 * U - 1 + 1)) :=
  linHash (nR U) (15 * U - 1) (2 * (6 * U - 1 + 1))
noncomputable def Es (s : BS (nS U)) (t : BS (2 * (6 * U - 1 + 1))) : BS (aL U 0) :=
  prefixBits (blockH 114 (mS U) (6 * U - 1) (3 * U) s t)

noncomputable def ER (j : ℕ) (r : BS (4 * gm d)) (w : BS (aL U j)) : BS (bL U j) :=
  prefixBits (blockH 4 (gm d) (hA U j - 1) (hA U j - 3 * U) r (prefixBits w))
noncomputable def ES (j : ℕ) (s : BS (4 * gm d)) (w : BS (bL U j)) : BS (aL U (j + 1)) :=
  prefixBits (blockH 4 (gm d) (hB U j - 1) (hB U j - 3 * U) s (prefixBits w))

/-- The advice, padded with `false`. -/
def advOf {a : ℕ} (α : Fin a → Bool) (i : ℕ) : Bool := if h : i < a then α ⟨i, h⟩ else false

/-- **The correlation breaker.** -/
noncomputable def cb17 (x y : BS d) {a : ℕ} (α : Fin a → Bool) : BS (aL U (J + 1)) :=
  cbF (zf U ℓ d) (pc U ℓ d) (ps U ℓ d) (slR U ℓ) (HR U d) (BHR U ℓ) (slS U ℓ) (HS U d) (BHS U ℓ)
    (HsR U d) (HsS U d) U ℓ (sl U) (Ew U) (Eq U) (Er U) (Es U) (ER U d) (ES U d) J id
    (prefixBits x) (seg x (L1 d) (L2 d)) (prefixBits y) (seg y (L1 d) (L2 d)) (advOf α)

/-! ### The extractor properties -/

lemma prefix_self {n : ℕ} (x : BS n) : (prefixBits x : BS n) = x := by
  funext i; simp [prefixBits]

/-- An extractor with a seed of equal length and a shorter output. -/
lemma IsSExt.wrap {β : Type} [Fintype β] [DecidableEq β] {n n' m m' : ℕ}
    {E : β → BS n → BS m} {k ε : ℝ} (h : IsSExt E k ε) (hn : n = n') (hm : m' ≤ m) :
    IsSExt (fun x (s : BS n') => (prefixBits (E x (prefixBits s)) : BS m')) k ε := by
  subst hn
  have h2 := h.comp_out (fun o => (prefixBits o : BS m')) (fun o' => prefix_fibre hm o')
  simpa only [prefix_self] using h2

variable {U d : ℕ}

lemma logb_le_of_le (hd : Real.logb 2 d ≤ U) {n : ℕ} (hn : n ≤ d) : Real.logb 2 n ≤ U := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · exact (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) (by exact_mod_cast hn)).trans hd

/-- `η = 2^{-U}`. -/
noncomputable def eta (U : ℕ) : ℝ := (2 : ℝ) ^ (-(U : ℝ))

lemma eta_pos (U : ℕ) : 0 < eta U := by unfold eta; positivity

lemma sext_HR (hU : 1 ≤ U) (hd : Real.logb 2 d ≤ U) (hL : nR U + 3 * U ≤ L2 d) :
    IsSExt (HR U d) (nR U + 2 * U) (eta U) := by
  have := hash_sext (n := L2 d) (b := nR U + 3 * U - 1) (r := nR U) (u := U) (by omega) (by omega)
    (logb_le_of_le hd (by unfold L2; omega))
  unfold HR eta; exact_mod_cast this

lemma sext_HS (hU : 1 ≤ U) (hd : Real.logb 2 d ≤ U) (hL : nS U + 3 * U ≤ L2 d) :
    IsSExt (HS U d) (nS U + 2 * U) (eta U) := by
  have := hash_sext (n := L2 d) (b := nS U + 3 * U - 1) (r := nS U) (u := U) (by omega) (by omega)
    (logb_le_of_le hd (by unfold L2; omega))
  unfold HS eta; exact_mod_cast this

lemma sext_HsR (hU : 1 ≤ U) (hd : Real.logb 2 d ≤ U) (hL : 4 * gm d + 3 * U ≤ L2 d) :
    IsSExt (HsR U d) (4 * gm d + 2 * U) (eta U) := by
  have := hash_sext (n := L2 d) (b := bH U d) (r := 4 * gm d) (u := U) (by unfold bH; omega)
    (by unfold bH; omega) (logb_le_of_le hd (by unfold L2; omega))
  unfold HsR eta; exact_mod_cast this

lemma sext_HsS (hU : 1 ≤ U) (hd : Real.logb 2 d ≤ U) (hL : 4 * gm d + 3 * U ≤ L2 d) :
    IsSExt (HsS U d) (4 * gm d + 2 * U) (eta U) := by
  have := hash_sext (n := L2 d) (b := bH U d) (r := 4 * gm d) (u := U) (by unfold bH; omega)
    (by unfold bH; omega) (logb_le_of_le hd (by unfold L2; omega))
  unfold HsS eta; exact_mod_cast this

lemma sext_Ew (hU : 1 ≤ U) (hd : Real.logb 2 d ≤ U) (hn : nR U ≤ d) :
    IsSExt (Ew U) (2 * (33 * U - 1 + 1) + 2 * U : ℕ) (eta U) := by
  have := hash_sext (n := nR U) (b := 69 * U - 1) (r := 2 * (33 * U - 1 + 1)) (u := U)
    (by unfold nR; omega) (by omega) (logb_le_of_le hd hn)
  unfold Ew eta; exact_mod_cast this

lemma sext_Eq (hU : 1 ≤ U) (hd : Real.logb 2 d ≤ U) (hn : aL U 0 ≤ d) :
    IsSExt (Eq U) (2 * (15 * U - 1 + 1) + 2 * U : ℕ) (eta U) := by
  have := hash_sext (n := aL U 0) (b := 33 * U - 1) (r := 2 * (15 * U - 1 + 1)) (u := U)
    (by unfold aL hA; simp; omega) (by omega) (logb_le_of_le hd hn)
  unfold Eq eta; exact_mod_cast this

lemma sext_Er (hU : 1 ≤ U) (hd : Real.logb 2 d ≤ U) (hn : nR U ≤ d) :
    IsSExt (Er U) (2 * (6 * U - 1 + 1) + 2 * U : ℕ) (eta U) := by
  have := hash_sext (n := nR U) (b := 15 * U - 1) (r := 2 * (6 * U - 1 + 1)) (u := U)
    (by unfold nR; omega) (by omega) (logb_le_of_le hd hn)
  unfold Er eta; exact_mod_cast this

lemma sext_Es (hU : 1 ≤ U) (hd : Real.logb 2 d ≤ U) (hn : mS U ≤ d) :
    IsSExt (Es U) (114 * mS U - ((mS U : ℝ) - 6 * U)) (114 * (eta U + eta U)) := by
  have := blockH_sext (t := 114) (m := mS U) (b := 6 * U - 1) (o := 3 * U) (u := U)
    (by unfold mS; omega) (by omega) (logb_le_of_le hd hn) (Δ := (mS U : ℝ) - 6 * U)
    (by push_cast; linarith)
  have h2 := this.comp_out (fun o => (prefixBits o : BS (aL U 0)))
    (fun o' => prefix_fibre (by unfold aL hA; simp; omega) o')
  unfold Es eta; push_cast at h2 ⊢; exact h2

lemma sext_BHR (hU : 1 ≤ U) {ℓ : ℕ} (hd : Real.logb 2 d ≤ U) (hn : mZ U ℓ ≤ d)
    (hm : nR U / 2 ≤ mZ U ℓ) :
    IsSExt (BHR U ℓ) (7 * mZ U ℓ + nR U / 2 : ℕ) (8 * (eta U + eta U)) := by
  have := blockH_sext (t := 8) (m := mZ U ℓ) (b := nR U / 2 - 1) (o := nR U / 2 - 3 * U) (u := U)
    (by unfold nR at *; omega) (by unfold nR; omega) (logb_le_of_le hd hn)
    (Δ := (mZ U ℓ : ℝ) - (nR U / 2 : ℕ))
    (by
      have : nR U / 2 - 3 * U + 3 * U = nR U / 2 := by unfold nR; omega
      have h' : ((nR U / 2 - 3 * U : ℕ) : ℝ) + 3 * U = (nR U / 2 : ℕ) := by exact_mod_cast this
      linarith)
  have h2 := IsSExt.wrap this (n' := nR U) (m' := 2 * (nR U + 3 * U - 1 + 1)) (by unfold nR; omega)
    (by unfold nR; omega)
  unfold BHR eta
  refine IsSExt.mono_k h2 ?_
  push_cast; linarith

lemma sext_BHS (hU : 1 ≤ U) {ℓ : ℕ} (hd : Real.logb 2 d ≤ U) (hn : mZ U ℓ ≤ d)
    (hm : nS U / 2 ≤ mZ U ℓ) :
    IsSExt (BHS U ℓ) (7 * mZ U ℓ + nS U / 2 : ℕ) (8 * (eta U + eta U)) := by
  have := blockH_sext (t := 8) (m := mZ U ℓ) (b := nS U / 2 - 1) (o := nS U / 2 - 3 * U) (u := U)
    (by unfold nS mS at *; omega) (by unfold nS mS; omega) (logb_le_of_le hd hn)
    (Δ := (mZ U ℓ : ℝ) - (nS U / 2 : ℕ))
    (by
      have : nS U / 2 - 3 * U + 3 * U = nS U / 2 := by unfold nS mS; omega
      have h' : ((nS U / 2 - 3 * U : ℕ) : ℝ) + 3 * U = (nS U / 2 : ℕ) := by exact_mod_cast this
      linarith)
  have h2 := IsSExt.wrap this (n' := nS U) (m' := 2 * (nS U + 3 * U - 1 + 1)) (by unfold nS mS; omega)
    (by unfold nS mS; omega)
  unfold BHS eta
  refine IsSExt.mono_k h2 ?_
  push_cast; linarith

lemma hB_eq (U j : ℕ) : hB U j + 6 * U = 2 * hA U j := by unfold hA hB; ring
lemma hA_succ (U j : ℕ) : hA U (j + 1) + 6 * U = 2 * hB U j := by unfold hA hB; rw [pow_succ]; ring
lemma hA_ge (U j : ℕ) : 6 * U ≤ hA U j := by unfold hA; omega
lemma hB_ge (U j : ℕ) : 6 * U ≤ hB U j := by unfold hB; omega

/-- The entropy asked by the growth extractors (vacuous when the seed is longer than a block). -/
noncomputable def kG (d h : ℕ) : ℝ := if h ≤ gm d then 3 * gm d + h else 4 * gm d + 1

lemma card_lt_large (n : ℕ) : (Fintype.card (BS n) : ℝ) < 2 ^ ((n : ℝ) + 1) := by
  rw [card_BS, Real.rpow_add (by norm_num), Real.rpow_one]
  have : (0 : ℝ) < 2 ^ (n : ℝ) := by positivity
  linarith

lemma sext_ER (hU : 1 ≤ U) (hd : Real.logb 2 d ≤ U) (j : ℕ) :
    IsSExt (ER U d j) (kG d (hA U j)) (4 * (eta U + eta U)) := by
  unfold kG
  split_ifs with hh
  · have := blockH_sext (t := 4) (m := gm d) (b := hA U j - 1) (o := hA U j - 3 * U) (u := U)
      (by have := hA_ge U j; omega) (by have := hA_ge U j; omega)
      (logb_le_of_le hd (by unfold gm; omega))
      (Δ := (gm d : ℝ) - hA U j)
      (by
        have : hA U j - 3 * U + 3 * U = hA U j := by have := hA_ge U j; omega
        have h' : ((hA U j - 3 * U : ℕ) : ℝ) + 3 * U = hA U j := by exact_mod_cast this
        linarith)
    have h2 := IsSExt.wrap this (n' := aL U j) (m' := bL U j) (by have := hA_ge U j; unfold aL; omega)
      (by have := hA_ge U j; have := hB_eq U j; unfold bL; omega)
    unfold ER eta
    refine IsSExt.mono_k h2 ?_
    push_cast; linarith
  · refine IsSExt.of_large _ _ ?_
    have := card_lt_large (4 * gm d); push_cast at this ⊢; linarith

lemma sext_ES (hU : 1 ≤ U) (hd : Real.logb 2 d ≤ U) (j : ℕ) :
    IsSExt (ES U d j) (kG d (hB U j)) (4 * (eta U + eta U)) := by
  unfold kG
  split_ifs with hh
  · have := blockH_sext (t := 4) (m := gm d) (b := hB U j - 1) (o := hB U j - 3 * U) (u := U)
      (by have := hB_ge U j; omega) (by have := hB_ge U j; omega)
      (logb_le_of_le hd (by unfold gm; omega))
      (Δ := (gm d : ℝ) - hB U j)
      (by
        have : hB U j - 3 * U + 3 * U = hB U j := by have := hB_ge U j; omega
        have h' : ((hB U j - 3 * U : ℕ) : ℝ) + 3 * U = hB U j := by exact_mod_cast this
        linarith)
    have h2 := IsSExt.wrap this (n' := bL U j) (m' := aL U (j + 1)) (by have := hB_ge U j; unfold bL; omega)
      (by have := hB_ge U j; have := hA_succ U j; unfold aL; omega)
    unfold ES eta
    refine IsSExt.mono_k h2 ?_
    push_cast; linarith
  · refine IsSExt.of_large _ _ ?_
    have := card_lt_large (4 * gm d); push_cast at this ⊢; linarith

end L17

end Prob
