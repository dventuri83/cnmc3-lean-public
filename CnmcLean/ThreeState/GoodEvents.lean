/-
# The good events and their consequences (Appendices D.2 and D.4)

`x` stands for `m^{1/128} = |ℳ|`, so that the parameters of Notation D.1 are (`l` is `ln m`):
`m = x^128`, `p = x^-144`, `δ = x^-4`, `τ = x^-8`, `δ_bal = 4δ/3`, `s_short = x^64`, `h = 6 x^64 l`,
`r₂ = 3 x^226`, `r₀ = x^240/2`, and `a₁`, `Λ`, `ν^*`, `v_h`, `r₁`, `a₂`, `z̄` as in the paper
(`pA1`, `pLam`, `pNu`, `pVh`, `pR1`, `pA2`, `pZ`).
-/
import CnmcLean.ThreeState.Construction

open Finset

-- the exponents of `x` go up to 282
set_option maxRecDepth 10000

namespace Cnmc

namespace ThreeState

variable {Q M : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]

/-! ### The parameters of Notation D.1 that are not powers of `m` -/

/-- `a₁ = (3m+5) ln 2`. -/
noncomputable def pA1 (x : ℝ) : ℝ := (3 * x ^ 128 + 5) * Real.log 2
/-- `Λ = 6 a₁/δ`. -/
noncomputable def pLam (x : ℝ) : ℝ := 6 * pA1 x * x ^ 4
/-- `ν^* = Λ/δ`. -/
noncomputable def pNu (x : ℝ) : ℝ := pLam x * x ^ 4
/-- `v_h = ν^*/p`: a box is heavy if it has at least `v_h` points. -/
noncomputable def pVh (x : ℝ) : ℝ := pNu x * x ^ 144
/-- `r₁ = (1+δ) p m³ + Λ`. -/
noncomputable def pR1 (x : ℝ) : ℝ := (1 + (x ^ 4)⁻¹) * x ^ 240 + pLam x
/-- `a₂ = ln(m · 2^{3m} · m^{3m})`. -/
noncomputable def pA2 (x l : ℝ) : ℝ := l + 3 * x ^ 128 * Real.log 2 + 3 * (x ^ 128 * l)
/-- The bound `6 max{e² p r₁, h a₂}` of (G3). -/
noncomputable def pY3 (x l : ℝ) : ℝ :=
  6 * max (Real.exp 2 * ((x ^ 144)⁻¹ * pR1 x)) (6 * x ^ 64 * l * pA2 x l)
/-- `z̄ = 3 e² p m² (ν^*/p)^{1/3} + 3 √(6 ln m) m^{7/4}` (Lemma D.10). -/
noncomputable def pZ (x l : ℝ) : ℝ :=
  3 * Real.exp 2 * (x ^ 144)⁻¹ * (x ^ 128) ^ 2 * pVh x ^ (1 / 3 : ℝ) + 3 * √(6 * l) * x ^ 224
/-- `δ₃ = 2(Λ+r₂)/(τ r₀)`. -/
noncomputable def pD3 (x : ℝ) : ℝ := 2 * (pLam x + 3 * x ^ 226) / ((x ^ 8)⁻¹ * (x ^ 240 / 2))

/-- `U₀(B,f)` (Definition D.6): the points of `B` moved by `f` whose cell box is short. -/
def shortPts (x : ℝ) (B : Fin 3 → Finset Q) (f : Tamper 3 Q) [DecidablePred fun q : Word 3 Q =>
    ∀ i, ((preSide B f i (f.apply q i)).card : ℝ) ≤ x ^ 64] : Finset (Word 3 Q) :=
  (box B).filter (fun q => f.apply q ≠ q ∧ ∀ i, ((preSide B f i (f.apply q i)).card : ℝ) ≤ x ^ 64)

/-- The decoder of Construction 5.1. The code is `(codeOf Pres lab).code`, whose encoder outputs a
uniformly random element of `Γ_μ`. -/
def codeOf (Pres : Finset (Word 3 Q)) (lab : Word 3 Q → M) : Decoder 3 Q M := ⟨dec Pres lab⟩

lemma codeOf_valid (Pres : Finset (Word 3 Q)) (lab : Word 3 Q → M) :
    (codeOf Pres lab).valid = validSet Pres := by
  ext c
  have : c ∈ (codeOf Pres lab).valid ↔ (dec Pres lab c).isSome = true :=
    ⟨fun hc => (Finset.mem_filter.1 hc).2, fun hc => Finset.mem_filter.2 ⟨mem_univ _, hc⟩⟩
  rw [this, dec]
  split_ifs with hc <;> simp [hc]

lemma dec_eq_some {Pres : Finset (Word 3 Q)} {lab : Word 3 Q → M} {c : Word 3 Q} {m : M} :
    dec Pres lab c = some m ↔ c ∈ validSet Pres ∧ lab c = m := by
  unfold dec; split_ifs with hc <;> simp [hc]

lemma dec_eq_none {Pres : Finset (Word 3 Q)} {lab : Word 3 Q → M} {c : Word 3 Q} :
    dec Pres lab c = none ↔ c ∉ validSet Pres := by
  unfold dec; split_ifs with hc <;> simp [hc]

/-- The number of the codewords of a message in a set of codewords. -/
lemma labCount_eq {Pres : Finset (Word 3 Q)} {lab : Word 3 Q → M} {Y : Finset (Word 3 Q)}
    (hY : Y ⊆ validSet Pres) (m : M) :
    (codeOf Pres lab).labCount Y m = (Y.filter (fun q => lab q = m)).card := by
  unfold Decoder.labCount
  congr 1
  ext c
  rw [Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun hc => ⟨hc.1, (dec_eq_some.1 hc.2).2⟩,
    fun hc => ⟨hc.1, dec_eq_some.2 ⟨hY hc.1, hc.2⟩⟩⟩

open scoped Classical in
/-- The five good events (G1), (G1'), (G2), (G3), (G4) of App. D.2. -/
structure Good (x l : ℝ) (Pres : Finset (Word 3 Q)) (lab : Word 3 Q → M) : Prop where
  G1 : ∀ X : Fin 3 → Finset Q,
    |((Pres ∩ box X).card : ℝ) - (x ^ 144)⁻¹ * (box X).card| ≤
      (x ^ 4)⁻¹ * ((x ^ 144)⁻¹ * (box X).card) + pLam x
  G1' : ∀ X : Fin 3 → Finset Q, (∀ i, (X i).Nonempty) →
    ((Pres ∩ box X).card : ℝ) <
      max (Real.exp 2 * ((x ^ 144)⁻¹ * (box X).card)) (2 * (∑ i, ((X i).card : ℝ)) * l)
  G2 : ((Pres \ validSet Pres).card : ℝ) ≤ 3 * x ^ 226
  G3 : ∀ (B : Fin 3 → Finset Q) (f : Tamper 3 Q),
    (((shortPts x B f).filter (fun q => q ∈ Pres ∧ f.apply q ∈ Pres)).card : ℝ) ≤
      pY3 x l
  G4 : ∀ X : Fin 3 → Finset Q, pVh x ≤ (box X).card →
    (codeOf Pres lab).imb (validSet Pres ∩ box X) ≤
      4 / 3 * (x ^ 4)⁻¹ * ((x ^ 144)⁻¹ * (box X).card)

/-! ### Elementary facts -/

/-- `c x^a ≤ x^b` when `c ≤ 4096^{b-a}`. -/
lemma mul_pow_le {x : ℝ} (hx : 4096 ≤ x) (a d : ℕ) {c : ℝ} (hc : c ≤ 4096 ^ d) :
    c * x ^ a ≤ x ^ (a + d) := by
  have h1 : (4096 : ℝ) ^ d ≤ x ^ d := pow_le_pow_left₀ (by norm_num) hx d
  rw [pow_add, mul_comm (x ^ a)]
  exact mul_le_mul_of_nonneg_right (hc.trans h1) (by positivity)

lemma exp_two_le : Real.exp 2 ≤ 8 := by
  have := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have := Real.exp_pos 1
  rw [h2]; nlinarith

/-- (N1): `Λ ≤ 18 m^{33/32}`. -/
lemma pLam_le {x : ℝ} (hx : 4096 ≤ x) : pLam x ≤ 18 * x ^ 132 := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have h2 : 100 * x ^ 0 ≤ x ^ (0 + 128) := mul_pow_le hx 0 128 (by norm_num)
  norm_num at h2
  have h3 : 6 * pA1 x ≤ 18 * x ^ 128 := by unfold pA1; nlinarith
  calc pLam x ≤ 18 * x ^ 128 * x ^ 4 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-- (N1): `Λ ≥ 12 m^{33/32}`. -/
lemma pLam_ge {x : ℝ} (hx : 4096 ≤ x) : 12 * x ^ 132 ≤ pLam x := by
  have hx0 : 0 < x := by linarith
  have h1 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : 0 < x ^ 128 := by positivity
  have h3 : 12 * x ^ 128 ≤ 6 * pA1 x := by unfold pA1; nlinarith
  calc 12 * x ^ 132 = 12 * x ^ 128 * x ^ 4 := by ring
    _ ≤ pLam x := mul_le_mul_of_nonneg_right h3 (by positivity)

lemma pLam_pos {x : ℝ} (hx : 4096 ≤ x) : 0 < pLam x := by
  have hx0 : 0 < x := by linarith
  exact lt_of_lt_of_le (by positivity) (pLam_ge hx)

lemma pVh_eq (x : ℝ) : pVh x = pLam x * x ^ 148 := by unfold pVh pNu; ring

lemma pVh_pos {x : ℝ} (hx : 4096 ≤ x) : 0 < pVh x := by
  have hx0 : 0 < x := by linarith
  rw [pVh_eq]; exact mul_pos (pLam_pos hx) (by positivity)

/-- The bounds of the proof of (N6). -/
lemma pR1_le {x : ℝ} (hx : 4096 ≤ x) : pR1 x ≤ 2 * x ^ 240 := by
  have hx0 : 0 < x := by linarith
  have h1 := pLam_le hx
  have h2 : 36 * x ^ 132 ≤ x ^ (132 + 108) := mul_pow_le hx 132 108 (by norm_num)
  have h3 : 2 * x ^ 236 ≤ x ^ (236 + 4) := mul_pow_le hx 236 4 (by norm_num)
  norm_num at h2 h3
  have h4 : (x ^ 4)⁻¹ * x ^ 240 = x ^ 236 := by
    rw [show x ^ 240 = x ^ 4 * x ^ 236 by rw [← pow_add], inv_mul_cancel_left₀ (by positivity)]
  unfold pR1
  rw [add_mul, h4]; linarith

lemma pY3_le {x l : ℝ} (hx : 4096 ≤ x) (hl : 6 * l ≤ x ^ 2) (hl0 : 0 ≤ l) :
    pY3 x l ≤ 6 * x ^ 196 := by
  have hx0 : 0 < x := by linarith
  unfold pY3
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)
  · calc Real.exp 2 * ((x ^ 144)⁻¹ * pR1 x) ≤ 8 * ((x ^ 144)⁻¹ * (2 * x ^ 240)) := by
          have h0 : 0 ≤ (x ^ 144)⁻¹ * (2 * x ^ 240) := by positivity
          have h1 : (x ^ 144)⁻¹ * pR1 x ≤ (x ^ 144)⁻¹ * (2 * x ^ 240) :=
            mul_le_mul_of_nonneg_left (pR1_le hx) (by positivity)
          exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 2).le).trans
            (mul_le_mul_of_nonneg_right exp_two_le h0)
      _ = 16 * x ^ 96 := by field_simp; norm_num
      _ ≤ x ^ (96 + 100) := mul_pow_le hx 96 100 (by norm_num)
      _ = _ := by norm_num
  · have h1 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have h2 : 8 * x ^ 128 ≤ x ^ (128 + 2) := mul_pow_le hx 128 2 (by norm_num)
    norm_num at h2
    have h3 : 1 ≤ x ^ 128 := one_le_pow₀ (by linarith)
    have h4 : x ^ 128 * (6 * l) ≤ x ^ 128 * x ^ 2 := mul_le_mul_of_nonneg_left hl (by positivity)
    have h5 : l ≤ x ^ 128 * l := le_mul_of_one_le_left hl0 h3
    have h6 : x ^ 128 * x ^ 2 = x ^ 130 := by ring
    have h7 : pA2 x l ≤ x ^ 130 := by unfold pA2; nlinarith
    have h8 : 0 ≤ pA2 x l := by
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      unfold pA2; positivity
    calc 6 * x ^ 64 * l * pA2 x l = x ^ 64 * (6 * l) * pA2 x l := by ring
      _ ≤ x ^ 64 * x ^ 2 * x ^ 130 := by gcongr
      _ = _ := by ring

lemma pZ_le {x l : ℝ} (hx : 4096 ≤ x) (hl : 6 * l ≤ x ^ 2) : pZ x l ≤ 4 * x ^ 225 := by
  have hx0 : 0 < x := by linarith
  have h1 : pVh x ^ (1 / 3 : ℝ) ≤ x ^ 94 := by
    have h2 : pVh x ≤ (x ^ 94) ^ (3 : ℝ) := by
      have h3 : 18 * x ^ 280 ≤ x ^ (280 + 2) := mul_pow_le hx 280 2 (by norm_num)
      have h4 : (x ^ 94) ^ (3 : ℝ) = x ^ (280 + 2) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
      rw [h4, pVh_eq]
      refine le_trans (le_trans (mul_le_mul_of_nonneg_right (pLam_le hx) (by positivity)) ?_) h3
      exact le_of_eq (by ring)
    calc _ ≤ ((x ^ 94) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (pVh_pos hx).le h2 (by norm_num)
      _ = _ := by rw [← Real.rpow_mul (by positivity)]; norm_num
  have h2 : √(6 * l) ≤ x := Real.sqrt_le_iff.2 ⟨hx0.le, hl⟩
  have h0 : 0 ≤ pVh x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (pVh_pos hx).le _
  have h3 : 24 * x ^ 206 ≤ x ^ (206 + 19) := mul_pow_le hx 206 19 (by norm_num)
  calc pZ x l ≤ 3 * 8 * (x ^ 144)⁻¹ * (x ^ 128) ^ 2 * x ^ 94 + 3 * x * x ^ 224 := by
        unfold pZ
        have := exp_two_le
        gcongr
    _ = 24 * x ^ 206 + 3 * x ^ 225 := by field_simp; ring
    _ ≤ _ := by norm_num at h3; linarith

/-- `δ₃ ≤ 84 m^{-3/64}`, as in the proof of (N4). -/
lemma pD3_le {x : ℝ} (hx : 4096 ≤ x) : pD3 x ≤ 84 * (x ^ 6)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have h1 := pLam_le hx
  have h2 : 1 * x ^ 132 ≤ x ^ (132 + 94) := mul_pow_le hx 132 94 (by norm_num)
  norm_num at h2
  have h3 : (x ^ 8)⁻¹ * (x ^ 240 / 2) = x ^ 232 / 2 := by
    rw [show x ^ 240 = x ^ 8 * x ^ 232 by rw [← pow_add]]; field_simp
  unfold pD3
  rw [h3, div_le_iff₀ (by positivity)]
  have h4 : 84 * (x ^ 6)⁻¹ * (x ^ 232 / 2) = 42 * x ^ 226 := by
    rw [show x ^ 232 = x ^ 6 * x ^ 226 by rw [← pow_add]]; field_simp; norm_num
  rw [h4]; linarith

lemma pD3_nonneg {x : ℝ} (hx : 4096 ≤ x) : 0 ≤ pD3 x := by
  have hx0 : 0 < x := by linarith
  have := pLam_pos hx
  unfold pD3; positivity

lemma card_box3 (X : Fin 3 → Finset Q) :
    ((box X).card : ℝ) = (X 0).card * (X 1).card * (X 2).card := by
  rw [Fintype.card_piFinset, Fin.prod_univ_three]; push_cast; ring

/-- Claim D.5 (partial Latin square). -/
lemma latin (Pres : Finset (Word 3 Q)) {q q' : Word 3 Q} (hq : q ∈ validSet Pres)
    (hq' : q' ∈ validSet Pres) {i j : Fin 3} (hij : i ≠ j) (h1 : q i = q' i) (h2 : q j = q' j) :
    q = q' := by
  by_contra hne
  exact (Finset.mem_filter.1 hq).2 q' (Finset.mem_filter.1 hq').1 (Ne.symm hne)
    ⟨i, j, hij, h1, h2⟩

lemma validSet_subset (Pres : Finset (Word 3 Q)) : validSet Pres ⊆ Pres := Finset.filter_subset _ _

/-! ### Long light cells (Lemma D.10) -/

/-- The coefficient `e² p r + √(6 ln m) m^{-1/4}` of the bound on one long light cell. -/
noncomputable def cellC (x l r : ℝ) : ℝ := Real.exp 2 * (x ^ 144)⁻¹ * r + √(6 * l) * (x ^ 32)⁻¹

/-- The bound on one cell, for sorted side sizes `a ≤ b ≤ c`; `r³ = v_h`. -/
lemma cell_bound_sorted {x l a b c n r : ℝ} (hx0 : 0 < x) (hl0 : 0 ≤ l) (hr : 0 ≤ r)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hlight : a * b * c < r ^ 3)
    (hbig : x ^ 64 < c) (hn0 : 0 ≤ n) (hn1 : n ≤ a * b)
    (hn2 : n ≤ max (Real.exp 2 * ((x ^ 144)⁻¹ * (a * b * c))) (2 * (a + b + c) * l)) :
    n ≤ cellC x l r * (b * c) := by
  have hb : 1 ≤ b := ha.trans hab
  have hc : 1 ≤ c := hb.trans hbc
  have hbc0 : 0 ≤ b * c := by positivity
  have hc0 : 0 ≤ c := by linarith
  -- `n ≤ min{b₁ + b₂, b₂'}` with `b₁ = e² p abc`, `b₂ = 6 c ln m` and `b₂' = ab`
  set b₁ : ℝ := Real.exp 2 * ((x ^ 144)⁻¹ * (a * b * c)) with hb₁
  set b₂ : ℝ := 6 * l * c with hb₂
  have hb₁0 : 0 ≤ b₁ := by positivity
  have hb₂0 : 0 ≤ b₂ := by positivity
  have hb₂' : 0 ≤ a * b := by positivity
  have h1 : n ≤ b₁ + b₂ := by
    refine hn2.trans (max_le (by linarith) ?_)
    have : 2 * (a + b + c) * l ≤ 6 * l * c := by
      have := mul_le_mul_of_nonneg_right (show 2 * (a + b + c) ≤ 6 * c by linarith) hl0
      linarith
    linarith
  -- the minimum is at most `b₁ + √(b₂ b₂')`
  have h2 : n ≤ b₁ + √(b₂ * (a * b)) := by
    calc n ≤ min (b₁ + b₂) (a * b) := le_min h1 hn1
      _ ≤ b₁ + min b₂ (a * b) := by
          rw [← min_add_add_left]
          exact min_le_min_left _ (by linarith)
      _ ≤ b₁ + √(b₂ * (a * b)) := by
          gcongr
          refine Real.le_sqrt_of_sq_le ?_
          rw [sq]
          exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hb₂0 hb₂') hb₂0
  -- the first term: `a³ ≤ abc < r³`
  have h3 : b₁ ≤ Real.exp 2 * (x ^ 144)⁻¹ * r * (b * c) := by
    have ha3 : a ^ 3 ≤ r ^ 3 := by
      have : a * a ≤ b * c := mul_le_mul hab (hab.trans hbc) (by linarith) (by linarith)
      nlinarith
    have ha' : a ≤ r := le_of_pow_le_pow_left₀ (by norm_num) hr ha3
    calc b₁ = Real.exp 2 * (x ^ 144)⁻¹ * a * (b * c) := by rw [hb₁]; ring
      _ ≤ _ := by gcongr
  -- the second term: `a ≤ b`, and then `c > m^{1/2}`
  have h4 : √(b₂ * (a * b)) ≤ √(6 * l) * (x ^ 32)⁻¹ * (b * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : (√(6 * l) * (x ^ 32)⁻¹ * (b * c)) ^ 2 =
        6 * l * (b * c) * b * ((x ^ 64)⁻¹ * c) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow, ← pow_mul]; ring
    have h6 : 1 ≤ (x ^ 64)⁻¹ * c := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact hbig.le
    calc b₂ * (a * b) = a * (6 * l * c * b) := by rw [hb₂]; ring
      _ ≤ b * (6 * l * c * b) := by gcongr
      _ = 6 * l * (b * c) * b := by ring
      _ ≤ _ := by rw [h5]; exact le_mul_of_one_le_right (by positivity) h6
  unfold cellC
  rw [add_mul]
  linarith

/-- The bound on one cell, for side sizes in any order. -/
lemma cell_bound {x l a b c n r : ℝ} (hx0 : 0 < x) (hl0 : 0 ≤ l) (hr : 0 ≤ r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hlight : a * b * c < r ^ 3)
    (hbig : x ^ 64 < a ∨ x ^ 64 < b ∨ x ^ 64 < c) (hn0 : 0 ≤ n)
    (hab : n ≤ a * b) (hac : n ≤ a * c) (hbc : n ≤ b * c)
    (hn2 : n ≤ max (Real.exp 2 * ((x ^ 144)⁻¹ * (a * b * c))) (2 * (a + b + c) * l)) :
    n ≤ cellC x l r * (a * b + a * c + b * c) := by
  have hi : 0 ≤ cellC x l r := by unfold cellC; positivity
  have p1 : 0 ≤ cellC x l r * (a * b) := by positivity
  have p2 : 0 ≤ cellC x l r * (a * c) := by positivity
  have p3 : 0 ≤ cellC x l r * (b * c) := by positivity
  rw [mul_add, mul_add]
  -- it suffices to treat the six orders
  have key : ∀ a' b' c' : ℝ, 1 ≤ a' → a' ≤ b' → b' ≤ c' → a' * b' * c' = a * b * c →
      a' + b' + c' = a + b + c → n ≤ a' * b' → x ^ 64 < c' → n ≤ cellC x l r * (b' * c') := by
    intro a' b' c' h1 h2 h3 h4 h5 h6 h7
    exact cell_bound_sorted hx0 hl0 hr h1 h2 h3 (by rw [h4]; exact hlight) h7 hn0 h6
      (by rw [h4, h5]; exact hn2)
  have hmax : ∀ c', a ≤ c' → b ≤ c' → c ≤ c' → x ^ 64 < c' := by
    intro c' h1 h2 h3; rcases hbig with h | h | h <;> linarith
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · have := key a b c ha h1 h2 rfl rfl hab (hmax c h3 h2 le_rfl); linarith
  · have := key a b c ha h1 h2 rfl rfl hab (hmax c (h1.trans h2) h2 le_rfl); linarith
  · have := key a c b ha h3 h2 (by ring) (by ring) hac (hmax b h1 le_rfl h2)
    rw [mul_comm c b] at this; linarith
  · have := key c a b hc h3 h1 (by ring) (by ring) (by linarith) (hmax b h1 le_rfl h2); linarith
  · have := key b a c hb h1 h3 (by ring) (by ring) (by linarith) (hmax c h3 h2 le_rfl); linarith
  · have := key b c a hb h2 h3 (by ring) (by ring) hbc (hmax a le_rfl h1 h3)
    rw [mul_comm c a] at this; linarith
  · have := key c b a hc h2 h1 (by ring) (by ring) (by linarith) (hmax a le_rfl h1 (h2.trans h1))
    rw [mul_comm b a] at this; linarith
  · have := key c b a hc h2 h1 (by ring) (by ring) (by linarith) (hmax a le_rfl h1 h3)
    rw [mul_comm b a] at this; linarith

/-- (pairsum): the products of two fibre sizes, summed over the targets in `V`. -/
lemma pairsum (Pres : Finset (Word 3 Q)) (B : Fin 3 → Finset Q) (f : Tamper 3 Q)
    {i j : Fin 3} (hij : i ≠ j) :
    ∑ w ∈ validSet Pres, ((preSide B f i (w i)).card : ℝ) * (preSide B f j (w j)).card ≤
      (Fintype.card Q : ℝ) ^ 2 := by
  have hfib : ∀ i : Fin 3, ∑ y : Q, ((preSide B f i y).card : ℝ) ≤ Fintype.card Q := by
    intro i
    rw [← Nat.cast_sum]
    have : (B i).card = ∑ y : Q, (preSide B f i y).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [← this]
    exact_mod_cast Finset.card_le_univ _
  have hinj : Set.InjOn (fun w : Word 3 Q => (w i, w j)) (validSet Pres : Set (Word 3 Q)) := by
    intro w hw w' hw' h
    simp only [Prod.mk.injEq] at h
    exact latin Pres hw hw' hij h.1 h.2
  calc _ = ∑ y ∈ (validSet Pres).image (fun w : Word 3 Q => (w i, w j)),
        ((preSide B f i y.1).card : ℝ) * (preSide B f j y.2).card :=
        (Finset.sum_image (f := fun y : Q × Q =>
          ((preSide B f i y.1).card : ℝ) * (preSide B f j y.2).card) hinj).symm
    _ ≤ ∑ y : Q × Q, ((preSide B f i y.1).card : ℝ) * (preSide B f j y.2).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = (∑ y, ((preSide B f i y).card : ℝ)) * ∑ y, ((preSide B f j y).card : ℝ) := by
        rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    _ ≤ (Fintype.card Q : ℝ) * Fintype.card Q :=
        mul_le_mul (hfib i) (hfib j) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Two coordinates determine a point of `V`: `|V ∩ X| ≤ |X_i| |X_j|`. -/
lemma valid_inter_box_le (Pres : Finset (Word 3 Q)) (X : Fin 3 → Finset Q) {i j : Fin 3}
    (hij : i ≠ j) : ((validSet Pres ∩ box X).card : ℝ) ≤ (X i).card * (X j).card := by
  rw [← Nat.cast_mul, ← Finset.card_product]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun w => (w i, w j)) ?_ ?_)
  · intro w hw
    have := Fintype.mem_piFinset.1 (Finset.mem_inter.1 hw).2
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨this i, this j⟩)
  · intro w hw w' hw' h
    simp only [Prod.mk.injEq] at h
    exact latin Pres (Finset.mem_inter.1 hw).1 (Finset.mem_inter.1 hw').1 hij h.1 h.2

open scoped Classical in
/-- Lemma D.10 (long light cells). The hypothesis `hG1` is (G1'). -/
theorem large_cells {x l : ℝ} (hx : 4096 ≤ x) (hl0 : 0 ≤ l)
    (hQ : (Fintype.card Q : ℝ) = x ^ 128) {Pres : Finset (Word 3 Q)}
    (hG1 : ∀ X : Fin 3 → Finset Q, (∀ i, (X i).Nonempty) → ((Pres ∩ box X).card : ℝ) <
      max (Real.exp 2 * ((x ^ 144)⁻¹ * (box X).card)) (2 * (∑ i, ((X i).card : ℝ)) * l))
    (B : Fin 3 → Finset Q) (f : Tamper 3 Q) :
    (((validSet Pres ∩ box B).filter (fun q => f.apply q ∈ validSet Pres ∧
        ((cbTo B f (f.apply q)).card : ℝ) < pVh x ∧
        ¬ ∀ i, ((preSide B f i (f.apply q i)).card : ℝ) ≤ x ^ 64)).card : ℝ) ≤ pZ x l := by
  set Z := (validSet Pres ∩ box B).filter (fun q => f.apply q ∈ validSet Pres ∧
        ((cbTo B f (f.apply q)).card : ℝ) < pVh x ∧
        ¬ ∀ i, ((preSide B f i (f.apply q i)).card : ℝ) ≤ x ^ 64) with hZ
  have hx0 : 0 < x := by linarith
  set r : ℝ := pVh x ^ (1 / 3 : ℝ) with hrdef
  have hr : 0 ≤ r := Real.rpow_nonneg (pVh_pos hx).le _
  have hr3 : r ^ 3 = pVh x := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (pVh_pos hx).le]; norm_num
  have hc0 : 0 ≤ cellC x l r := by unfold cellC; positivity
  have hZmem : ∀ q ∈ Z, q ∈ validSet Pres ∧ q ∈ cbTo B f (f.apply q) := by
    intro q hq
    obtain ⟨hq1, -⟩ := Finset.mem_filter.1 hq
    obtain ⟨hV, hB⟩ := Finset.mem_inter.1 hq1
    refine ⟨hV, Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨?_, rfl⟩⟩
    exact Fintype.mem_piFinset.1 hB i
  have h1 : (Z.card : ℝ) ≤ ∑ w ∈ Z.image f.apply, ((validSet Pres ∩ cbTo B f w).card : ℝ) := by
    rw [← Nat.cast_sum]
    refine Nat.cast_le.2 ((Finset.card_le_card fun q hq => ?_).trans Finset.card_biUnion_le)
    exact Finset.mem_biUnion.2 ⟨f.apply q, Finset.mem_image_of_mem _ hq,
      Finset.mem_inter.2 (hZmem q hq)⟩
  let s : Fin 3 → Word 3 Q → ℝ := fun i w => ((preSide B f i (w i)).card : ℝ)
  have h2 : ∀ w ∈ Z.image f.apply, ((validSet Pres ∩ cbTo B f w).card : ℝ) ≤
      cellC x l r * (s 0 w * s 1 w + s 0 w * s 2 w + s 1 w * s 2 w) := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨-, -, hlight, hbig⟩ := Finset.mem_filter.1 hq
    have hne : ∀ i, (preSide B f i (f.apply q i)).Nonempty := fun i =>
      ⟨q i, Fintype.mem_piFinset.1 (hZmem q hq).2 i⟩
    have hs1 : ∀ i, 1 ≤ s i (f.apply q) := fun i => by
      simp only [s]; exact_mod_cast (hne i).card_pos
    have hG := hG1 (fun i => preSide B f i (f.apply q i)) hne
    rw [card_box3, Fin.sum_univ_three] at hG
    rw [card_box3, ← hr3] at hlight
    refine cell_bound hx0 hl0 hr (hs1 0) (hs1 1) (hs1 2) hlight ?_ (Nat.cast_nonneg _)
      (valid_inter_box_le Pres _ (by decide)) (valid_inter_box_le Pres _ (by decide))
      (valid_inter_box_le Pres _ (by decide)) ?_
    · push Not at hbig
      obtain ⟨i, hi⟩ := hbig
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    · refine le_trans ?_ hG.le
      exact_mod_cast Finset.card_le_card
        (Finset.inter_subset_inter_right (validSet_subset Pres))
  have hsub : Z.image f.apply ⊆ validSet Pres := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw
    exact (Finset.mem_filter.1 hq).2.1
  calc (Z.card : ℝ) ≤ ∑ w ∈ Z.image f.apply,
        cellC x l r * (s 0 w * s 1 w + s 0 w * s 2 w + s 1 w * s 2 w) :=
        h1.trans (Finset.sum_le_sum h2)
    _ ≤ ∑ w ∈ validSet Pres, cellC x l r * (s 0 w * s 1 w + s 0 w * s 2 w + s 1 w * s 2 w) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = cellC x l r * (∑ w ∈ validSet Pres, s 0 w * s 1 w + ∑ w ∈ validSet Pres, s 0 w * s 2 w +
        ∑ w ∈ validSet Pres, s 1 w * s 2 w) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ cellC x l r * ((x ^ 128) ^ 2 + (x ^ 128) ^ 2 + (x ^ 128) ^ 2) := by
        have a1 := pairsum Pres B f (i := 0) (j := 1) (by decide)
        have a2 := pairsum Pres B f (i := 0) (j := 2) (by decide)
        have a3 := pairsum Pres B f (i := 1) (j := 2) (by decide)
        rw [hQ] at a1 a2 a3
        gcongr
    _ = pZ x l := by unfold cellC pZ; rw [← hrdef]; field_simp; ring

end ThreeState

end Cnmc
