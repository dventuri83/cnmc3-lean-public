/-
# The modified extractor, and Theorem 2.8 (Definition C.27, Theorem C.28, Appendix C.7.4)

`sharp_family` holds for *every* way of splitting the inputs into blocks of the prescribed lengths
and of encoding the field elements. This file contains the layout which is written in the paper.
`paperExt` is Definition C.27 on bit strings, literally:

* `x = (x₁, x₂)`, `x₂ = (x₃, x₄, x₅)`, consecutive blocks of `n₁; n₃, n₄` and the remaining bits;
* `z = IP(x₁, y₁)`, the first `r` coordinates of the product in `𝔽_{2^{n₁}}`;
* `p_u(z) = Σ_{i < d_pol} u^{(i)} z^i`, `d_pol = ⌈n₂/r⌉`, where `u^{(0)}` consists of the last `r`
  bits of `u`, `u^{(1)}` of the `r` bits before them, and so on, and the last block is padded with
  zeros in front;
* the advice is the concatenation `x₁ ‖ y₁ ‖ p_{x₂}(z) ‖ p_{y₂}(z)`;
* the output consists of the first `ℓ` bits of `IExt(y₄, v_{[d_ie]})`.

The elements of `𝔽_{2^{n₁}}` and `𝔽_{2^r}` are strings of coordinates through any two bijections
`eL`, `eK` that map the bitwise xor to the sum (that is, the coordinates in any `𝔽₂`-basis).
`paperExt_eq` shows that `paperExt` is an instance of `sharpExt`.
-/
import CnmcLean.Explicit.ExtParams

open Finset Filter

namespace Cnmc

namespace Explicit

/-! ### Blocks of a bit string -/

/-- The `k` bits of `u` that start at position `a` (`false` outside of `u`). -/
def seg {m : ℕ} (u : Bits m) (a k : ℕ) : Bits k :=
  fun i => if h : a + i.val < m then u ⟨a + i.val, h⟩ else false

/-- The block `u^{(j)}`: `r` consecutive bits, counted from the end of `u`; the bits before the
beginning of `u` are zeros. -/
def blockR {m : ℕ} (u : Bits m) (r j : ℕ) : Bits r :=
  fun t => if h : (j + 1) * r ≤ m + t.val then
    u ⟨m + t.val - (j + 1) * r, by
      have := t.isLt
      have : r ≤ (j + 1) * r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega⟩ else false

/-- The concatenation `a ‖ b ‖ c ‖ d`, as a string of length `N`. -/
def cat4 {p r : ℕ} (N : ℕ) (a b : Bits p) (c d : Bits r) : Bits N := fun i =>
  if h1 : i.val < p then a ⟨i.val, h1⟩
  else if h2 : i.val - p < p then b ⟨i.val - p, h2⟩
  else if h3 : i.val - p - p < r then c ⟨i.val - p - p, h3⟩
  else if h4 : i.val - p - p - r < r then d ⟨i.val - p - p - r, h4⟩
  else false

lemma splitBits_snd {n a b : ℕ} (h : n = a + b) (x : Bits n) (i : Fin b) :
    (splitBits a b h x).2 i = x ⟨a + i.val, by omega⟩ := by
  simp only [splitBits, Equiv.trans_apply, Equiv.sumArrowEquivProdArrow_apply_snd,
    Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, finSumFinEquiv_apply_right]
  congr 1

lemma seg_of_lt {m a k : ℕ} (u : Bits m) (i : Fin k) (h : a + i.val < m) :
    seg u a k i = u ⟨a + i.val, h⟩ := dite_eq_left h

lemma splitBits_eq_seg {n a b : ℕ} (h : n = a + b) (x : Bits n) :
    splitBits a b h x = (seg x 0 a, seg x a b) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [splitBits_fst]
    change _ = seg x 0 a i
    rw [seg_of_lt _ _ (by omega)]; congr 1; ext; simp
  · rw [splitBits_snd]
    change _ = seg x a b i
    rw [seg_of_lt _ _ (by omega)]

/-- The blocks of `u` from the second on are the blocks of `u` without its last `r` bits. -/
lemma blockR_succ {m m' : ℕ} (r j : ℕ) (hm : m = m' + r) (u : Bits m) :
    blockR u r (j + 1) = blockR (seg u 0 m') r j := by
  funext t
  have e : (j + 1 + 1) * r = (j + 1) * r + r := by ring
  have ht := t.isLt
  have hr : r ≤ (j + 1) * r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold blockR
  by_cases h : (j + 1) * r ≤ m' + t.val
  · rw [dite_eq_left (by omega), dite_eq_left h, seg_of_lt _ _ (by simp only; omega)]
    congr 1; ext; simp only; omega
  · rw [dite_eq_right (by omega), dite_eq_right h]

/-- Blocks which lie completely before the beginning of `u` are zero. -/
lemma blockR_zero {m r j : ℕ} (u : Bits m) (h : m ≤ j * r) : blockR u r j = fun _ => false := by
  funext t
  have e : (j + 1) * r = j * r + r := by ring
  have ht := t.isLt
  exact dite_eq_right (by omega)

/-- The first `Dm` blocks determine `u`, if they cover it. -/
lemma blockR_injective {m r Dm : ℕ} (hr : 0 < r) (hD : m ≤ r * Dm) {u v : Bits m}
    (h : ∀ j : Fin Dm, blockR u r j = blockR v r j) : u = v := by
  funext p
  have hp := p.isLt
  set q := m - 1 - p.val with hq
  have hj : q / r < Dm := by rw [Nat.div_lt_iff_lt_mul hr, mul_comm]; omega
  have hmod := Nat.mod_lt q hr
  have hdiv := Nat.div_add_mod q r
  have e : (q / r + 1) * r = r * (q / r) + r := by ring
  have h1 := congrFun (h ⟨q / r, hj⟩) ⟨r - 1 - q % r, by omega⟩
  unfold blockR at h1
  simp only at h1
  rw [dite_eq_left (by omega), dite_eq_left (by omega)] at h1
  have e2 : m + (r - 1 - q % r) - (q / r + 1) * r = p.val := by omega
  simpa only [e2] using h1

/-- `(x₃, x₄, x₅')` as one string. -/
def join3 {a b c : ℕ} (w : Bits a × Bits b × Bits c) : Bits (a + b + c) :=
  Fin.append (Fin.append w.1 w.2.1) w.2.2

lemma join3_injective {a b c : ℕ} : Function.Injective (join3 (a := a) (b := b) (c := c)) := by
  rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ h
  have h3 : w = w' := by
    funext i; have := congrFun h (Fin.natAdd (a + b) i); simpa [join3] using this
  have h2 : v = v' := by
    funext i
    have := congrFun h (Fin.castAdd c (Fin.natAdd a i)); simpa [join3] using this
  have h1 : u = u' := by
    funext i
    have := congrFun h (Fin.castAdd c (Fin.castAdd b i)); simpa [join3] using this
  rw [h1, h2, h3]

lemma join3_seg {m a b c : ℕ} (h : a + b + c ≤ m) (u : Bits m) :
    join3 (seg u 0 a, seg u a b, seg u (a + b) c) = seg u 0 (a + b + c) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [join3, Fin.append_left]
      rw [seg_of_lt _ _ (by omega), seg_of_lt _ _ (by simp only [Fin.val_castAdd]; omega)]
      rfl
    · simp only [join3, Fin.append_left, Fin.append_right]
      rw [seg_of_lt _ _ (by omega),
        seg_of_lt _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)]
      congr 1; ext; simp
  · simp only [join3, Fin.append_right]
    rw [seg_of_lt _ _ (by omega), seg_of_lt _ _ (by simp only [Fin.val_natAdd]; omega)]
    congr 1; ext; simp

lemma cat4_injective {p r N : ℕ} (hN : N = 2 * p + 2 * r) {a b a' b' : Bits p} {c d c' d' : Bits r}
    (h : cat4 N a b c d = cat4 N a' b' c' d') : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · have hi := i.isLt
    have := congrFun h ⟨i.val, by omega⟩
    simpa [cat4] using this
  · have hi := i.isLt
    have := congrFun h ⟨p + i.val, by omega⟩
    simpa [cat4] using this
  · have hi := i.isLt
    have := congrFun h ⟨p + (p + i.val), by omega⟩
    simpa [cat4] using this
  · have hi := i.isLt
    have := congrFun h ⟨p + (p + (r + i.val)), by omega⟩
    simpa [cat4] using this

/-! ### The extractor of Definition C.27 -/

/-- `p_u(z) = Σ_{i<d_pol} u^{(i)} z^i`, with `d_pol = ⌈n₂/r⌉` and `n₂` the length of `u`. -/
def paperP {m r : ℕ} {K : Type} [Field K] (eK : Bits r ≃ K) (u : Bits m) (z : K) : K :=
  ∑ i ∈ range (m ⌈/⌉ r), eK (blockR u r i) * z ^ i

/-- **Definition C.27, literally**: the function `Ext` with output length `l`. -/
noncomputable def paperExt {C cv αie Cie : ℝ} (F1 : CBFam C cv) (F2 : IEFam αie Cie) (n : ℕ)
    {L K : Type} [Field L] [Field K] (eL : Bits (shN1 C n) ≃ L) (eK : Bits (shR C n) ≃ K) (l : ℕ)
    (x y : Bits n) : Bits l :=
  let x₁ : Bits (shN1 C n) := seg x 0 _
  let y₁ : Bits (shN1 C n) := seg y 0 _
  let x₂ : Bits (n - shN1 C n) := seg x (shN1 C n) _
  let y₂ : Bits (n - shN1 C n) := seg y (shN1 C n) _
  let x₃ : Bits (shN3 n) := seg x₂ 0 _
  let y₃ : Bits (shN3 n) := seg y₂ 0 _
  let y₄ : Bits (shN4 n) := seg y₂ (shN3 n) _
  let z : K := eK (prefixBits (eL.symm (eL x₁ * eL y₁)))
  let adv : Bits (shA C n) :=
    cat4 _ x₁ y₁ (eK.symm (paperP eK x₂ z)) (eK.symm (paperP eK y₂ z))
  let v := F1.cb (shN3 n) (shA C n) (shEcb C n) x₃ y₃ adv
  prefixBits (F2.ext (shN4 n) (shEie cv αie Cie n) y₄ (prefixBits v))

instance decTriple (a b c : ℕ) : DecidableEq (Bits a × Bits b × Bits c) := inferInstance

/-- **Definition C.27**: the map `Φ(x, y) = (x₁, x̃₂, x₃, y₁, ỹ₂, y₃)`. -/
noncomputable def paperPhi {C : ℝ} (n : ℕ) {L K : Type} [Field L] [Field K] (eL : Bits (shN1 C n) ≃ L)
    (eK : Bits (shR C n) ≃ K) (x y : Bits n) :
    (Bits (shN1 C n) × Bits (shR C n) × Bits (shN3 n)) ×
      (Bits (shN1 C n) × Bits (shR C n) × Bits (shN3 n)) :=
  let x₁ : Bits (shN1 C n) := seg x 0 _
  let y₁ : Bits (shN1 C n) := seg y 0 _
  let x₂ : Bits (n - shN1 C n) := seg x (shN1 C n) _
  let y₂ : Bits (n - shN1 C n) := seg y (shN1 C n) _
  let z : K := eK (prefixBits (eL.symm (eL x₁ * eL y₁)))
  ((x₁, eK.symm (paperP eK x₂ z), seg x₂ 0 _), (y₁, eK.symm (paperP eK y₂ z), seg y₂ 0 _))

section Instance

variable {C : ℝ} {n : ℕ} {L K : Type} [Field L] [Fintype L] [Field K] [Fintype K]

/-- `π`: the first `r` coordinates. -/
def layπ {a r : ℕ} (hr : r ≤ a) {eL : Bits a ≃ L} {eK : Bits r ≃ K} (hL : XorAdd eL)
    (hK : XorAdd eK) : L →+ K :=
  AddMonoidHom.mk' (fun w => eK (prefixBits (eL.symm w))) fun u v => by
    have h : eL.symm (u + v) = fun i => xor (eL.symm u i) (eL.symm v i) := by
      rw [Equiv.symm_apply_eq, hL, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h, ← hK]
    congr 1
    funext i
    have := i.isLt
    simp only [prefixBits]
    rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]

omit [Fintype L] [Fintype K] in
lemma layπ_surjective {a r : ℕ} (hr : r ≤ a) {eL : Bits a ≃ L} {eK : Bits r ≃ K} (hL : XorAdd eL)
    (hK : XorAdd eK) : Function.Surjective (layπ hr hL hK) := by
  intro w
  refine ⟨eL (prefixBits (eK.symm w)), ?_⟩
  change eK (prefixBits (eL.symm (eL (prefixBits (eK.symm w))))) = w
  rw [Equiv.symm_apply_apply, ← Equiv.eq_symm_apply]
  funext i
  have := i.isLt
  simp only [prefixBits]
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]

/-- `ι₂`: the blocks `u^{(1)}, …, u^{(D_m)}`. -/
noncomputable def layι (eK : Bits (shR C n) ≃ K) :
    Bits (shN3 n) × Bits (shN4 n) × Bits (shN5 C n) → Fin (shDm C n) → K :=
  fun w j => eK (blockR (join3 w) (shR C n) j)

omit [Field K] [Fintype K] in
lemma layι_injective (hr : 0 < shR C n) (eK : Bits (shR C n) ≃ K) :
    Function.Injective (layι (n := n) (C := C) eK) := by
  intro w w' h
  refine join3_injective (blockR_injective hr (Dm := shDm C n) ?_ fun j => ?_)
  · exact (Nat.lt_mul_div_succ _ hr).le
  · exact eK.injective (congrFun h j)

/-- `eA`: the concatenation. -/
noncomputable def layA (eL : Bits (shN1 C n) ≃ L) (eK : Bits (shR C n) ≃ K) :
    L × L × K × K ≃ Bits (shA C n) :=
  Equiv.ofBijective
    (fun w => cat4 _ (eL.symm w.1) (eL.symm w.2.1) (eK.symm w.2.2.1) (eK.symm w.2.2.2)) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
        obtain ⟨h1, h2, h3, h4⟩ := cat4_injective rfl h
        simp only [EmbeddingLike.apply_eq_iff_eq] at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
      · simp only [Fintype.card_prod, card_bits, ← Fintype.card_congr eL, ← Fintype.card_congr eK,
          ← pow_add]
        congr 1; unfold shA; ring)

/-- `eR`: the blocks `x₃`, `x₄`, the last `r` bits, and the bits between them. -/
noncomputable def layR (h : shN1 C n + shN3 n + shN4 n + shR C n ≤ n)
    (eK : Bits (shR C n) ≃ K) :
    Bits (n - shN1 C n) ≃ Bits (shN3 n) × Bits (shN4 n) × K × Bits (shN5 C n) :=
  have hn5 : shN5 C n = n - (shN1 C n + shN3 n + shN4 n + shR C n) := rfl
  Equiv.ofBijective
    (fun u => (seg u 0 _, seg u (shN3 n) _, eK (blockR u (shR C n) 0),
      seg u (shN3 n + shN4 n) _)) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun u v huv => ?_, ?_⟩
      · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at huv
        obtain ⟨h1, h2, h3, h4⟩ := huv
        funext p
        have hp := p.isLt
        by_cases c1 : p.val < shN3 n
        · have := congrFun h1 ⟨p.val, c1⟩
          simpa [seg] using this
        by_cases c2 : p.val < shN3 n + shN4 n
        · have := congrFun h2 ⟨p.val - shN3 n, by omega⟩
          have e : shN3 n + (p.val - shN3 n) = p.val := by omega
          simpa [seg, e] using this
        by_cases c3 : p.val < shN3 n + shN4 n + shN5 C n
        · have := congrFun h4 ⟨p.val - (shN3 n + shN4 n), by omega⟩
          have e : shN3 n + shN4 n + (p.val - (shN3 n + shN4 n)) = p.val := by omega
          simpa [seg, e] using this
        · have := congrFun h3 ⟨p.val - (shN3 n + shN4 n + shN5 C n), by omega⟩
          have e : n - shN1 C n + (p.val - (shN3 n + shN4 n + shN5 C n)) - (0 + 1) * shR C n =
              p.val := by omega
          unfold blockR at this
          simp only at this
          rw [dite_eq_left (by omega), dite_eq_left (by omega)] at this
          simpa only [e] using this
      · simp only [Fintype.card_prod, card_bits, ← Fintype.card_congr eK, ← pow_add]
        congr 1; omega)

omit [Field L] [Fintype L] in
/-- The polynomial of the paper is the one of `sharpExt`. -/
lemma polP_lay (h : shN1 C n + shN3 n + shN4 n + shR C n ≤ n) (hr : 0 < shR C n)
    {eK : Bits (shR C n) ≃ K} (hK : XorAdd eK) (a : L) (u : Bits (n - shN1 C n)) (z : K) :
    polP (layι eK) (a, layR h eK u) z = paperP eK u z := by
  have hn5 : shN5 C n = n - (shN1 C n + shN3 n + shN4 n + shR C n) := rfl
  have hm : n - shN1 C n = shN3 n + shN4 n + shN5 C n + shR C n := by omega
  have hrest : rest (a, layR h eK u) =
      (seg u 0 (shN3 n), seg u (shN3 n) (shN4 n), seg u (shN3 n + shN4 n) (shN5 C n)) := rfl
  have h1 : polP (layι eK) (a, layR h eK u) z =
      ∑ i ∈ range (shDm C n + 1), eK (blockR u (shR C n) i) * z ^ i := by
    rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, ← Fin.sum_univ_eq_sum_range
      (fun i => eK (blockR u (shR C n) (i + 1)) * z ^ (i + 1))]
    unfold polP tailP
    rw [hrest]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [layι, join3_seg (by omega), blockR_succ (m' := shN3 n + shN4 n + shN5 C n) _ _ hm]
  rw [h1]
  refine (Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_).symm
  · rw [Finset.mem_range] at hi ⊢
    refine lt_of_lt_of_le hi ?_
    rw [ceilDiv_le_iff_le_mul hr, hm]
    have := (Nat.lt_mul_div_succ (shN3 n + shN4 n + shN5 C n) hr).le
    have e : shR C n * (shDm C n + 1) = shR C n * shDm C n + shR C n := by ring
    rw [e]
    exact Nat.add_le_add_right this _
  · rw [Finset.mem_range, not_lt, ceilDiv_le_iff_le_mul hr, mul_comm] at hi
    rw [blockR_zero u hi, hK.zero, zero_mul]

/-- **The extractor of Definition C.27 is an instance of `sharpExt`.** -/
theorem paperExt_eq [DecidableEq L] [DecidableEq K] {cv αie Cie : ℝ} (F1 : CBFam C cv)
    (F2 : IEFam αie Cie) (h : shN1 C n + shN3 n + shN4 n + shR C n ≤ n) (hr : 0 < shR C n)
    (hr1 : shR C n ≤ shN1 C n) {eL : Bits (shN1 C n) ≃ L} {eK : Bits (shR C n) ≃ K}
    (hL : XorAdd eL) (hK : XorAdd eK) (l : ℕ) :
    paperExt F1 F2 n eL eK l =
      sharpExt F1 F2 n (layπ hr1 hL hK) (layι eK) (layA eL eK) eL (layR h eK) l := by
  funext x y
  have hin : ∀ w : Bits n, sharpInput C n eL (layR h eK) w =
      (eL (seg w 0 _), layR h eK (seg w (shN1 C n) _)) := by
    intro w
    simp only [sharpInput, Equiv.trans_apply, splitBits_eq_seg, Equiv.prodCongr_apply, Prod.map]
  unfold sharpExt extT
  rw [hin, hin]
  simp only [polP_lay h hr hK]
  simp only [layA, Equiv.ofBijective_apply, Equiv.symm_apply_apply]
  rfl

/-- The map `Φ` of Definition C.27 is an instance of `sharpPhi`. -/
theorem paperPhi_eq [DecidableEq L] [DecidableEq K] (h : shN1 C n + shN3 n + shN4 n + shR C n ≤ n)
    (hr : 0 < shR C n) (hr1 : shR C n ≤ shN1 C n) {eL : Bits (shN1 C n) ≃ L}
    {eK : Bits (shR C n) ≃ K} (hL : XorAdd eL) (hK : XorAdd eK) (x y : Bits n) :
    sharpPhi C n (layπ hr1 hL hK) (layι eK) eL (layR h eK) x y =
      let φ := paperPhi n eL eK x y
      ((eL φ.1.1, eK φ.1.2.1, φ.1.2.2), (eL φ.2.1, eK φ.2.2.1, φ.2.2.2)) := by
  have hin : ∀ w : Bits n, sharpInput C n eL (layR h eK) w =
      (eL (seg w 0 _), layR h eK (seg w (shN1 C n) _)) := by
    intro w
    simp only [sharpInput, Equiv.trans_apply, splitBits_eq_seg, Equiv.prodCongr_apply, Prod.map]
  unfold sharpPhi PhiT
  rw [hin, hin]
  simp only [polP_lay h hr hK, paperPhi, Equiv.apply_symm_apply]
  rfl

end Instance

/-! ### Theorem C.28 for the layout of the paper -/

/-- The size conditions for the layout hold for every large `n`. -/
lemma layout_sizes {C : ℝ} (hC : 0 < C) : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
    shN1 C n + shN3 n + shN4 n + shR C n ≤ n ∧ 0 < shR C n ∧ shR C n ≤ shN1 C n := by
  have hα0 := shα_pos hC
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (ev_lin 32 (shα C) hα0)
  refine ⟨N0, fun n hn => ?_⟩
  have A1 := hN0 n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hαn : shα C * n ≤ 1 / 200 / 51 * n := mul_le_mul_of_nonneg_right (shα_le C) hn0
  have fn1 : (shN1 C n : ℝ) ≤ shα C * n := Nat.floor_le (by positivity)
  have fr : (shR C n : ℝ) ≤ shα C * n / 4 := Nat.floor_le (by positivity)
  have fr' : shα C * n / 4 < shR C n + 1 := Nat.lt_floor_add_one _
  have fn3 : (shN3 n : ℝ) ≤ 1 / 200 * n := Nat.floor_le (mul_nonneg (by unfold shρ; norm_num) hn0)
  refine ⟨?_, ?_, Nat.floor_le_floor (by linarith)⟩
  · have : ((shN1 C n + shN3 n + 30 * shN3 n + shR C n : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  · have : (0 : ℝ) < shR C n := by linarith
    exact_mod_cast this

/-- Bits as elements of `𝔽₂`. -/
def bitZ : Bool ≃ ZMod 2 :=
  ⟨fun t => if t then 1 else 0, fun s => decide (s = 1), by decide, by decide⟩

lemma bitZ_xor : ∀ s t : Bool, bitZ (xor s t) = bitZ s + bitZ t := by decide

/-- Encodings as in the paper exist: the coordinates in an `𝔽₂`-basis of `𝔽_{2^a}`, `a ≥ 1`. -/
lemma exists_xorAdd {a : ℕ} (ha : a ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (e : Bits a ≃ L), XorAdd e := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 a) := Fintype.ofFinite _
  let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 a) (GaloisField.finrank 2 ha)
  refine ⟨GaloisField 2 a, inferInstance, inferInstance,
    (Equiv.piCongrRight fun _ => bitZ).trans b.equivFun.symm.toEquiv, fun u v => ?_⟩
  change b.equivFun.symm (fun i => bitZ (xor (u i) (v i))) =
    b.equivFun.symm (fun i => bitZ (u i)) + b.equivFun.symm (fun i => bitZ (v i))
  rw [← map_add]
  congr 1
  funext i
  exact bitZ_xor _ _

/-- The length `n₅ = n₂ - n₃ - n₄` of the paper. -/
noncomputable def paperN5 (C : ℝ) (n : ℕ) : ℕ := n - shN1 C n - shN3 n - shN4 n

/-- **Theorem C.28** (i), (ii), for the functions `Ext` and `Φ` of Definition C.27. Here
`δ_Li = shGamma C`, `c_out = shCout cv αie Cie`, `c_err = shCerr C cv αie Cie` and
`ℓ_max = shLmax F2 n`. In (ii), there are exactly `2^{2n₄+2n₅-2r-ℓ}` pairs. -/
theorem modified_extractor {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) (d0 n0' : ℕ) :
    ∃ N0 : ℕ, ∀ (F1 : CBFam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' →
    ∀ n : ℕ, N0 ≤ n → shCout cv αie Cie * n ≤ shLmax (cv := cv) F2 n ∧
    ∀ l : ℕ, l ≤ shLmax (cv := cv) F2 n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (shN1 C n) ≃ L) (eK : Bits (shR C n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExt F1 F2 n eL eK l) ((1 - shGamma C) * n)
        ((2 : ℝ) ^ (-(shCerr C cv αie Cie * n))) ∧
      ∀ (φ : (Bits (shN1 C n) × Bits (shR C n) × Bits (shN3 n)) ×
          (Bits (shN1 C n) × Bits (shR C n) × Bits (shN3 n))) (w : Bits l),
        (univ.filter fun p : Bits n × Bits n => paperPhi n eL eK p.1 p.2 = φ ∧
        paperExt F1 F2 n eL eK l p.1 p.2 = w).card * 2 ^ (2 * shR C n + l) =
          2 ^ (2 * shN4 n + 2 * paperN5 C n) := by
  classical
  obtain ⟨N0, h0⟩ := sharp_family hC hcv hai0 hai1 hCie d0 n0'
  obtain ⟨N1, h1⟩ := layout_sizes (C := C) (by linarith)
  refine ⟨max N0 N1, fun F1 F2 hdF hnF n hn => ?_⟩
  obtain ⟨hs, hr, hr1⟩ := h1 n (le_of_max_le_right hn)
  obtain ⟨hout, h2⟩ := h0 F1 F2 hdF hnF n (le_of_max_le_left hn)
  refine ⟨hout, fun l hl L K _ _ eL eK hL hK => ?_⟩
  letI : Fintype L := Fintype.ofEquiv _ eL
  letI : Fintype K := Fintype.ofEquiv _ eK
  obtain ⟨hNM, hcount⟩ := h2 l hl L K (by rw [← Fintype.card_congr eL, card_bits])
    (by rw [← Fintype.card_congr eK, card_bits]) _ (layπ_surjective hr1 hL hK) _
    (layι_injective hr eK) (layA eL eK) eL (layR hs eK)
  rw [paperExt_eq F1 F2 hs hr hr1 hL hK l]
  refine ⟨hNM, fun φ w => ?_⟩
  have h3 := hcount ((eL φ.1.1, eK φ.1.2.1, φ.1.2.2), (eL φ.2.1, eK φ.2.2.1, φ.2.2.2)) w
  have e1 : (univ.filter fun p : Bits n × Bits n => paperPhi n eL eK p.1 p.2 = φ ∧
      sharpExt F1 F2 n (layπ hr1 hL hK) (layι eK) (layA eL eK) eL (layR hs eK) l p.1 p.2 = w) =
      univ.filter fun p : Bits n × Bits n => sharpPhi C n (layπ hr1 hL hK) (layι eK) eL
        (layR hs eK) p.1 p.2 =
          ((eL φ.1.1, eK φ.1.2.1, φ.1.2.2), (eL φ.2.1, eK φ.2.2.1, φ.2.2.2)) ∧
        sharpExt F1 F2 n (layπ hr1 hL hK) (layι eK) (layA eL eK) eL (layR hs eK) l p.1 p.2 =
          w := by
    refine Finset.filter_congr fun p _ => and_congr_left fun _ => ?_
    rw [paperPhi_eq hs hr hr1 hL hK]
    constructor
    · intro h; simp only [h]
    · intro h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := h
      exact Prod.ext (Prod.ext a1 (Prod.ext a2 a3)) (Prod.ext b1 (Prod.ext b2 b3))
  rw [e1]
  have h5 : paperN5 C n = shN5 C n + shR C n := by unfold paperN5 shN5; omega
  calc _ = _ * 2 ^ l * 2 ^ (2 * shR C n) := by rw [pow_add]; ring
    _ = _ := by rw [h3, ← pow_add, h5]; congr 1; ring

/-! ### Proof of Theorem 2.8 -/

/-- **Theorem 2.8** (i), (ii) for the function `Ext` of Definition C.27, without the running times.
The constant `c` depends only on the constants of (L1) and (L2). -/
theorem extractor_theorem {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 / 4 ∧ ∀ d0 n0' : ℕ,
    ∃ N0 : ℕ, ∀ (F1 : CBFam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' →
    ∀ n : ℕ, N0 ≤ n → ∀ l : ℕ, (l : ℝ) ≤ c * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (shN1 C n) ≃ L) (eK : Bits (shR C n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExt F1 F2 n eL eK l) ((1 - c) * n) ((2 : ℝ) ^ (-(c * n : ℝ))) ∧
      OneBalanced (paperExt F1 F2 n eL eK l) := by
  classical
  have hC0 : 0 < C := by linarith
  obtain ⟨c, hc0, hc1⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 4) (min (shGamma C)
    (min (shCout cv αie Cie) (shCerr C cv αie Cie))) from
    lt_min (by norm_num) (lt_min (shGamma_pos hC0) (lt_min (shCout_pos hcv hai0 hCie)
      (shCerr_pos hC0 hcv hai0 hCie))))
  have c4 : (c : ℝ) ≤ 1 / 4 := hc1.le.trans (min_le_left _ _)
  have hc1 := hc1.le.trans (min_le_right _ _)
  have cγ : (c : ℝ) ≤ shGamma C := hc1.trans (min_le_left _ _)
  have hc1 := hc1.trans (min_le_right _ _)
  have cout : (c : ℝ) ≤ shCout cv αie Cie := hc1.trans (min_le_left _ _)
  have cerr : (c : ℝ) ≤ shCerr C cv αie Cie := hc1.trans (min_le_right _ _)
  refine ⟨c, by exact_mod_cast hc0, by
    have : ((c : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; exact c4
    exact_mod_cast this, fun d0 n0' => ?_⟩
  obtain ⟨N0, h0⟩ := modified_extractor hC hcv hai0 hai1 hCie d0 n0'
  obtain ⟨N1, h1⟩ := layout_sizes (C := C) hC0
  refine ⟨max N0 N1, fun F1 F2 hdF hnF n hn l hl L K _ _ eL eK hL hK => ?_⟩
  obtain ⟨hs, hr, hr1⟩ := h1 n (le_of_max_le_right hn)
  obtain ⟨hout, h2⟩ := h0 F1 F2 hdF hnF n (le_of_max_le_left hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlmax : l ≤ shLmax (cv := cv) F2 n := by
    have : (l : ℝ) ≤ (shLmax (cv := cv) F2 n : ℝ) :=
      hl.trans ((mul_le_mul_of_nonneg_right cout hn0).trans hout)
    exact_mod_cast this
  obtain ⟨hNM, hcount⟩ := h2 l hlmax L K eL eK hL hK
  refine ⟨?_, fun w => ?_⟩
  · -- (i): Lemma 2.7 and the choice of `c`
    refine IsNMExt.mono (IsNMExt.mono_error hNM ?_) (by gcongr)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  · -- (ii): `x` and `y` begin with `1` iff `Φ(x, y) ∈ ℛ₁`
    set R1 : Finset ((Bits (shN1 C n) × Bits (shR C n) × Bits (shN3 n)) ×
        (Bits (shN1 C n) × Bits (shR C n) × Bits (shN3 n))) :=
      (SigOne (shN1 C n) ×ˢ univ) ×ˢ (SigOne (shN1 C n) ×ˢ univ) with hR1
    have hn1 : 0 < shN1 C n := hr.trans_le hr1
    have hnn : 0 < n := by omega
    have hfirst : ∀ x : Bits n, FirstOne x ↔ FirstOne (seg x 0 (shN1 C n)) := by
      intro x
      have e : seg x 0 (shN1 C n) ⟨0, hn1⟩ = x ⟨0, hnn⟩ := by
        rw [seg_of_lt x _ (by simpa using hnn)]
        congr 1
      constructor
      · intro h _; exact e.trans (h hnn)
      · intro h _; exact e.symm.trans (h hn1)
    have hcardR : R1.card * 4 = 2 ^ (2 * shN1 C n + 2 * shR C n + 2 * shN3 n) := by
      have e1 := card_SigOne hn1
      rw [hR1, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_prod,
        card_bits, card_bits]
      calc _ = ((SigOne (shN1 C n)).card * 2) ^ 2 * (2 ^ shR C n * 2 ^ shN3 n) ^ 2 := by ring
        _ = _ := by rw [e1]; ring
    have hsum : (onePre (paperExt F1 F2 n eL eK l) w).card = ∑ φ ∈ R1,
        (univ.filter fun p : Bits n × Bits n => paperPhi n eL eK p.1 p.2 = φ ∧
          paperExt F1 F2 n eL eK l p.1 p.2 = w).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Bits n × Bits n =>
        paperPhi n eL eK p.1 p.2) (t := R1)]
      · refine Finset.sum_congr rfl fun φ hφ => ?_
        congr 1
        ext p
        simp only [onePre, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨-, -, h⟩, h'⟩; exact ⟨h', h⟩
        · rintro ⟨h', h⟩
          subst h'
          obtain ⟨h1, h2⟩ := Finset.mem_product.1 hφ
          exact ⟨⟨(hfirst _).2 (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2,
            (hfirst _).2 (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2, h⟩, rfl⟩
      · intro p hp
        obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
        refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩,
          Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩⟩)
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfirst _).1 h1⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfirst _).1 h2⟩
    have h5 : shN1 C n + shN3 n + shN4 n + paperN5 C n = n := by unfold paperN5; omega
    have key : (onePre (paperExt F1 F2 n eL eK l) w).card * 2 ^ (l + 2) * 2 ^ (2 * shR C n) =
        2 ^ (2 * n) * 2 ^ (2 * shR C n) := by
      calc _ = (∑ φ ∈ R1, (univ.filter fun p : Bits n × Bits n =>
            paperPhi n eL eK p.1 p.2 = φ ∧ paperExt F1 F2 n eL eK l p.1 p.2 = w).card *
              2 ^ (2 * shR C n + l)) * 4 := by
            rw [hsum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun φ _ => ?_
            rw [pow_add, pow_add]; ring
        _ = (R1.card * 4) * 2 ^ (2 * shN4 n + 2 * paperN5 C n) := by
            rw [Finset.sum_congr rfl fun φ _ => hcount φ w, Finset.sum_const, smul_eq_mul]; ring
        _ = _ := by
            rw [hcardR, ← pow_add, ← pow_add]; congr 1; omega
    exact Nat.eq_of_mul_eq_mul_right (by positivity) key

end Explicit

end Cnmc
