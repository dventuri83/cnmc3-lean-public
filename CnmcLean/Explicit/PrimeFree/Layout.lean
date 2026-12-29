/-
# The extractor without primes on bit strings (Definition C.29, Theorem C.30, Corollary C.31)

The copy of `PaperLayout.lean` for the lengths of Definition C.29: `paperExtFlat` is Definition C.29
literally, `paperExtFlat_eq` shows that it is an instance of `flatExt`, `modified_extractor_flat` is
Theorem C.30 and `extractor_theorem_flat` is Corollary C.31.
-/
import CnmcLean.Explicit.PrimeFree.Family
import CnmcLean.Explicit.PaperLayout

open Finset Filter

namespace Cnmc

namespace Explicit


/-- **Definition C.29, literally**: the function `Ext♭` with output length `l` (the layout of
`paperExt`, with the lengths of Definition C.29 and the correlation breaker of (L1♭)). -/
noncomputable def paperExtFlat {C cv αie Cie : ℝ} (F1 : CB17Fam C cv) (F2 : IEFam αie Cie) (n : ℕ)
    {L K : Type} [Field L] [Field K] (eL : Bits (flN1 C n) ≃ L) (eK : Bits (flR C n) ≃ K) (l : ℕ)
    (x y : Bits n) : Bits l :=
  let x₁ : Bits (flN1 C n) := seg x 0 _
  let y₁ : Bits (flN1 C n) := seg y 0 _
  let x₂ : Bits (n - flN1 C n) := seg x (flN1 C n) _
  let y₂ : Bits (n - flN1 C n) := seg y (flN1 C n) _
  let x₃ : Bits (shN3 n) := seg x₂ 0 _
  let y₃ : Bits (shN3 n) := seg y₂ 0 _
  let y₄ : Bits (shN4 n) := seg y₂ (shN3 n) _
  let z : K := eK (prefixBits (eL.symm (eL x₁ * eL y₁)))
  let adv : Bits (flA C n) :=
    cat4 _ x₁ y₁ (eK.symm (paperP eK x₂ z)) (eK.symm (paperP eK y₂ z))
  let v := F1.cb (shN3 n) (flA C n) (flEcb C n) x₃ y₃ adv
  prefixBits (F2.ext (shN4 n) (shEie cv αie Cie n) y₄ (prefixBits v))


/-- **Definition C.29**: the map `Φ(x, y) = (x₁, x̃₂, x₃, y₁, ỹ₂, y₃)`. -/
noncomputable def paperPhiFlat {C : ℝ} (n : ℕ) {L K : Type} [Field L] [Field K] (eL : Bits (flN1 C n) ≃ L)
    (eK : Bits (flR C n) ≃ K) (x y : Bits n) :
    (Bits (flN1 C n) × Bits (flR C n) × Bits (shN3 n)) ×
      (Bits (flN1 C n) × Bits (flR C n) × Bits (shN3 n)) :=
  let x₁ : Bits (flN1 C n) := seg x 0 _
  let y₁ : Bits (flN1 C n) := seg y 0 _
  let x₂ : Bits (n - flN1 C n) := seg x (flN1 C n) _
  let y₂ : Bits (n - flN1 C n) := seg y (flN1 C n) _
  let z : K := eK (prefixBits (eL.symm (eL x₁ * eL y₁)))
  ((x₁, eK.symm (paperP eK x₂ z), seg x₂ 0 _), (y₁, eK.symm (paperP eK y₂ z), seg y₂ 0 _))

section InstanceFlat

variable {C : ℝ} {n : ℕ} {L K : Type} [Field L] [Fintype L] [Field K] [Fintype K]

/-- `ι₂`: the blocks `u^{(1)}, …, u^{(D_m)}`. -/
noncomputable def layιF (eK : Bits (flR C n) ≃ K) :
    Bits (shN3 n) × Bits (shN4 n) × Bits (flN5 C n) → Fin (flDm C n) → K :=
  fun w j => eK (blockR (join3 w) (flR C n) j)

omit [Field K] [Fintype K] in
lemma layιF_injective (hr : 0 < flR C n) (eK : Bits (flR C n) ≃ K) :
    Function.Injective (layιF (n := n) (C := C) eK) := by
  intro w w' h
  refine join3_injective (blockR_injective hr (Dm := flDm C n) ?_ fun j => ?_)
  · exact (Nat.lt_mul_div_succ _ hr).le
  · exact eK.injective (congrFun h j)

/-- `eA`: the concatenation. -/
noncomputable def layAF (eL : Bits (flN1 C n) ≃ L) (eK : Bits (flR C n) ≃ K) :
    L × L × K × K ≃ Bits (flA C n) :=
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
        congr 1; unfold flA; ring)

/-- `eR`: the blocks `x₃`, `x₄`, the last `r` bits, and the bits between them. -/
noncomputable def layRF (h : flN1 C n + shN3 n + shN4 n + flR C n ≤ n)
    (eK : Bits (flR C n) ≃ K) :
    Bits (n - flN1 C n) ≃ Bits (shN3 n) × Bits (shN4 n) × K × Bits (flN5 C n) :=
  have hn5 : flN5 C n = n - (flN1 C n + shN3 n + shN4 n + flR C n) := rfl
  Equiv.ofBijective
    (fun u => (seg u 0 _, seg u (shN3 n) _, eK (blockR u (flR C n) 0),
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
        by_cases c3 : p.val < shN3 n + shN4 n + flN5 C n
        · have := congrFun h4 ⟨p.val - (shN3 n + shN4 n), by omega⟩
          have e : shN3 n + shN4 n + (p.val - (shN3 n + shN4 n)) = p.val := by omega
          simpa [seg, e] using this
        · have := congrFun h3 ⟨p.val - (shN3 n + shN4 n + flN5 C n), by omega⟩
          have e : n - flN1 C n + (p.val - (shN3 n + shN4 n + flN5 C n)) - (0 + 1) * flR C n =
              p.val := by omega
          unfold blockR at this
          simp only at this
          rw [dite_eq_left (by omega), dite_eq_left (by omega)] at this
          simpa only [e] using this
      · simp only [Fintype.card_prod, card_bits, ← Fintype.card_congr eK, ← pow_add]
        congr 1; omega)

omit [Field L] [Fintype L] in
/-- The polynomial of the paper is the one of `flatExt`. -/
lemma polP_layF (h : flN1 C n + shN3 n + shN4 n + flR C n ≤ n) (hr : 0 < flR C n)
    {eK : Bits (flR C n) ≃ K} (hK : XorAdd eK) (a : L) (u : Bits (n - flN1 C n)) (z : K) :
    polP (layιF eK) (a, layRF h eK u) z = paperP eK u z := by
  have hn5 : flN5 C n = n - (flN1 C n + shN3 n + shN4 n + flR C n) := rfl
  have hm : n - flN1 C n = shN3 n + shN4 n + flN5 C n + flR C n := by omega
  have hrest : rest (a, layRF h eK u) =
      (seg u 0 (shN3 n), seg u (shN3 n) (shN4 n), seg u (shN3 n + shN4 n) (flN5 C n)) := rfl
  have h1 : polP (layιF eK) (a, layRF h eK u) z =
      ∑ i ∈ range (flDm C n + 1), eK (blockR u (flR C n) i) * z ^ i := by
    rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, ← Fin.sum_univ_eq_sum_range
      (fun i => eK (blockR u (flR C n) (i + 1)) * z ^ (i + 1))]
    unfold polP tailP
    rw [hrest]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [layιF, join3_seg (by omega), blockR_succ (m' := shN3 n + shN4 n + flN5 C n) _ _ hm]
  rw [h1]
  refine (Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_).symm
  · rw [Finset.mem_range] at hi ⊢
    refine lt_of_lt_of_le hi ?_
    rw [ceilDiv_le_iff_le_mul hr, hm]
    have := (Nat.lt_mul_div_succ (shN3 n + shN4 n + flN5 C n) hr).le
    have e : flR C n * (flDm C n + 1) = flR C n * flDm C n + flR C n := by ring
    rw [e]
    exact Nat.add_le_add_right this _
  · rw [Finset.mem_range, not_lt, ceilDiv_le_iff_le_mul hr, mul_comm] at hi
    rw [blockR_zero u hi, hK.zero, zero_mul]

/-- **The extractor of Definition C.29 is an instance of `flatExt`.** -/
theorem paperExtFlat_eq [DecidableEq L] [DecidableEq K] {cv αie Cie : ℝ} (F1 : CB17Fam C cv)
    (F2 : IEFam αie Cie) (h : flN1 C n + shN3 n + shN4 n + flR C n ≤ n) (hr : 0 < flR C n)
    (hr1 : flR C n ≤ flN1 C n) {eL : Bits (flN1 C n) ≃ L} {eK : Bits (flR C n) ≃ K}
    (hL : XorAdd eL) (hK : XorAdd eK) (l : ℕ) :
    paperExtFlat F1 F2 n eL eK l =
      flatExt F1 F2 n (layπ hr1 hL hK) (layιF eK) (layAF eL eK) eL (layRF h eK) l := by
  funext x y
  have hin : ∀ w : Bits n, flatInput C n eL (layRF h eK) w =
      (eL (seg w 0 _), layRF h eK (seg w (flN1 C n) _)) := by
    intro w
    simp only [flatInput, Equiv.trans_apply, splitBits_eq_seg, Equiv.prodCongr_apply, Prod.map]
  unfold flatExt extT
  rw [hin, hin]
  simp only [polP_layF h hr hK]
  simp only [layAF, Equiv.ofBijective_apply, Equiv.symm_apply_apply]
  rfl

/-- The map `Φ` of Definition C.29 is an instance of `flatPhi`. -/
theorem paperPhiFlat_eq [DecidableEq L] [DecidableEq K] (h : flN1 C n + shN3 n + shN4 n + flR C n ≤ n)
    (hr : 0 < flR C n) (hr1 : flR C n ≤ flN1 C n) {eL : Bits (flN1 C n) ≃ L}
    {eK : Bits (flR C n) ≃ K} (hL : XorAdd eL) (hK : XorAdd eK) (x y : Bits n) :
    flatPhi C n (layπ hr1 hL hK) (layιF eK) eL (layRF h eK) x y =
      let φ := paperPhiFlat n eL eK x y
      ((eL φ.1.1, eK φ.1.2.1, φ.1.2.2), (eL φ.2.1, eK φ.2.2.1, φ.2.2.2)) := by
  have hin : ∀ w : Bits n, flatInput C n eL (layRF h eK) w =
      (eL (seg w 0 _), layRF h eK (seg w (flN1 C n) _)) := by
    intro w
    simp only [flatInput, Equiv.trans_apply, splitBits_eq_seg, Equiv.prodCongr_apply, Prod.map]
  unfold flatPhi PhiT
  rw [hin, hin]
  simp only [polP_layF h hr hK, paperPhiFlat, Equiv.apply_symm_apply]
  rfl

end InstanceFlat

/-! ### Theorem C.30 for the layout of the paper -/

/-- The size conditions for the layout hold for every large `n`. -/
lemma layout_sizes_flat {C : ℝ} (hC : 0 < C) : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
    flN1 C n + shN3 n + shN4 n + flR C n ≤ n ∧ 0 < flR C n ∧ flR C n ≤ flN1 C n := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((ev_flE_ge hC 8).and
    (ev_flE_le hC (by norm_num : (0 : ℝ) < 1 / 200 / 80)))
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨A1, A2⟩ := hN0 n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have fn3 : (shN3 n : ℝ) ≤ 1 / 200 * n := Nat.floor_le (mul_nonneg (by unfold shρ; norm_num) hn0)
  have fr : (flR C n : ℝ) ≤ flE C n := by
    unfold flR; exact_mod_cast Nat.div_le_self _ _
  have h8 : 8 ≤ flE C n := by exact_mod_cast A1
  refine ⟨?_, ?_, Nat.div_le_self _ _⟩
  · have : ((flN1 C n + shN3 n + 30 * shN3 n + flR C n : ℕ) : ℝ) ≤ n := by
      push_cast; unfold flN1; linarith
    exact_mod_cast this
  · unfold flR; omega

/-- The length `n₅ = n₂ - n₃ - n₄` of the paper. -/
noncomputable def paperN5Flat (C : ℝ) (n : ℕ) : ℕ := n - flN1 C n - shN3 n - shN4 n

/-- **Theorem C.30** (i), (ii), for the functions `Ext♭` and `Φ` of Definition C.29: `Ext♭` is an
`(n - D, 2^{-E/25})`-non-malleable extractor. Here `c♭_out = shCout cv αie Cie` and
`ℓ_max = shLmax F2 n`. In (ii), there are exactly `2^{2n₄+2n₅-2r-ℓ}` pairs. -/
theorem modified_extractor_flat {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) (d0 n0' : ℕ) :
    ∃ N0 : ℕ, ∀ (F1 : CB17Fam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' →
    ∀ n : ℕ, N0 ≤ n → shCout cv αie Cie * n ≤ shLmax (cv := cv) F2 n ∧
    ∀ l : ℕ, l ≤ shLmax (cv := cv) F2 n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (flN1 C n) ≃ L) (eK : Bits (flR C n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExtFlat F1 F2 n eL eK l) ((n : ℝ) - flD C n)
        ((2 : ℝ) ^ (-((flE C n : ℝ) / 25))) ∧
      ∀ (φ : (Bits (flN1 C n) × Bits (flR C n) × Bits (shN3 n)) ×
          (Bits (flN1 C n) × Bits (flR C n) × Bits (shN3 n))) (w : Bits l),
        (univ.filter fun p : Bits n × Bits n => paperPhiFlat n eL eK p.1 p.2 = φ ∧
        paperExtFlat F1 F2 n eL eK l p.1 p.2 = w).card * 2 ^ (2 * flR C n + l) =
          2 ^ (2 * shN4 n + 2 * paperN5Flat C n) := by
  classical
  obtain ⟨N0, h0⟩ := flat_family hC hcv hai0 hai1 hCie d0 n0'
  obtain ⟨N1, h1⟩ := layout_sizes_flat (C := C) (by linarith)
  refine ⟨max N0 N1, fun F1 F2 hdF hnF n hn => ?_⟩
  obtain ⟨hs, hr, hr1⟩ := h1 n (le_of_max_le_right hn)
  obtain ⟨hout, h2⟩ := h0 F1 F2 hdF hnF n (le_of_max_le_left hn)
  refine ⟨hout, fun l hl L K _ _ eL eK hL hK => ?_⟩
  letI : Fintype L := Fintype.ofEquiv _ eL
  letI : Fintype K := Fintype.ofEquiv _ eK
  obtain ⟨hNM, hcount⟩ := h2 l hl L K (by rw [← Fintype.card_congr eL, card_bits])
    (by rw [← Fintype.card_congr eK, card_bits]) _ (layπ_surjective hr1 hL hK) _
    (layιF_injective hr eK) (layAF eL eK) eL (layRF hs eK)
  rw [paperExtFlat_eq F1 F2 hs hr hr1 hL hK l]
  refine ⟨hNM, fun φ w => ?_⟩
  have h3 := hcount ((eL φ.1.1, eK φ.1.2.1, φ.1.2.2), (eL φ.2.1, eK φ.2.2.1, φ.2.2.2)) w
  have e1 : (univ.filter fun p : Bits n × Bits n => paperPhiFlat n eL eK p.1 p.2 = φ ∧
      flatExt F1 F2 n (layπ hr1 hL hK) (layιF eK) (layAF eL eK) eL (layRF hs eK) l p.1 p.2 = w) =
      univ.filter fun p : Bits n × Bits n => flatPhi C n (layπ hr1 hL hK) (layιF eK) eL
        (layRF hs eK) p.1 p.2 =
          ((eL φ.1.1, eK φ.1.2.1, φ.1.2.2), (eL φ.2.1, eK φ.2.2.1, φ.2.2.2)) ∧
        flatExt F1 F2 n (layπ hr1 hL hK) (layιF eK) (layAF eL eK) eL (layRF hs eK) l p.1 p.2 =
          w := by
    refine Finset.filter_congr fun p _ => and_congr_left fun _ => ?_
    rw [paperPhiFlat_eq hs hr hr1 hL hK]
    constructor
    · intro h; simp only [h]
    · intro h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := h
      exact Prod.ext (Prod.ext a1 (Prod.ext a2 a3)) (Prod.ext b1 (Prod.ext b2 b3))
  rw [e1]
  have h5 : paperN5Flat C n = flN5 C n + flR C n := by unfold paperN5Flat flN5; omega
  calc _ = _ * 2 ^ l * 2 ^ (2 * flR C n) := by rw [pow_add]; ring
    _ = _ := by rw [h3, ← pow_add, h5]; congr 1; ring

/-! ### Proof of Corollary C.31 -/

/-- The parameter `c♭(n) = E/(25n)` of Corollary C.31. -/
noncomputable def flC (C : ℝ) (n : ℕ) : ℝ := (flE C n : ℝ) / (25 * n)

lemma flC_mul {C : ℝ} {n : ℕ} (hn : 0 < n) : flC C n * n = (flE C n : ℝ) / 25 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold flC; field_simp

lemma flC_pos {C : ℝ} {n : ℕ} (hn : 0 < n) (hE : 0 < flE C n) : 0 < flC C n := by
  unfold flC; have : (0 : ℝ) < flE C n := by exact_mod_cast hE
  positivity

lemma flC_le (C : ℝ) (n : ℕ) : flC C n ≤ 1 / 25 := by
  unfold flC
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have h1 : (flE C n : ℝ) ≤ n := by exact_mod_cast flE_le_n C n
    have h2 : (0 : ℝ) < n := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity)]; linarith

/-- **Corollary C.31** (i), (ii) for the function `Ext♭` of Definition C.29, without the running
times: with `c♭(n) = E/(25n)`, for all large `n` and every `ℓ ≤ c♭(n) n`, `Ext♭` is a
`((1-c♭(n))n, 2^{-c♭(n)n})`-non-malleable extractor, and it is one-balanced. -/
theorem extractor_theorem_flat {C cv αie Cie : ℝ} (hC : 1 < C) (hcv : 0 < cv) (hai0 : 0 < αie)
    (hai1 : αie < 1) (hCie : 0 < Cie) (d0 n0' : ℕ) :
    ∃ N0 : ℕ, ∀ (F1 : CB17Fam C cv) (F2 : IEFam αie Cie), F1.d₀ ≤ d0 → F2.n₀ ≤ n0' →
    ∀ n : ℕ, N0 ≤ n → 0 < flC C n ∧ ∀ l : ℕ, (l : ℝ) ≤ flC C n * n →
    ∀ (L K : Type) [Field L] [Field K]
      (eL : Bits (flN1 C n) ≃ L) (eK : Bits (flR C n) ≃ K), XorAdd eL → XorAdd eK →
    IsNMExt (paperExtFlat F1 F2 n eL eK l) ((1 - flC C n) * n) ((2 : ℝ) ^ (-(flC C n * n))) ∧
      OneBalanced (paperExtFlat F1 F2 n eL eK l) := by
  classical
  have hC0 : 0 < C := by linarith
  have hco := shCout_pos hcv hai0 hCie
  obtain ⟨N0, h0⟩ := modified_extractor_flat hC hcv hai0 hai1 hCie d0 n0'
  obtain ⟨N1, h1⟩ := layout_sizes_flat (C := C) hC0
  obtain ⟨N2, h2'⟩ := eventually_atTop.1 ((ev_flE_ge hC0 4).and
    (ev_flE_le hC0 (by positivity : (0 : ℝ) < 25 * shCout cv αie Cie)))
  refine ⟨max (max N0 N1) (max N2 1), fun F1 F2 hdF hnF n hn => ?_⟩
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hnN1 : N1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hnN2 : N2 ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  obtain ⟨hE4, hEc⟩ := h2' n hnN2
  have hE4' : 4 ≤ flE C n := by exact_mod_cast hE4
  refine ⟨flC_pos hn1 (by omega), fun l hl L K _ _ eL eK hL hK => ?_⟩
  obtain ⟨hs, hr, hr1⟩ := h1 n hnN1
  obtain ⟨hout, h2⟩ := h0 F1 F2 hdF hnF n hnN0
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [flC_mul hn1] at hl ⊢
  have hlmax : l ≤ shLmax (cv := cv) F2 n := by
    have : (l : ℝ) ≤ (shLmax (cv := cv) F2 n : ℝ) := by
      refine hl.trans (le_trans ?_ hout)
      have : (flE C n : ℝ) / 25 ≤ shCout cv αie Cie * n := by linarith
      exact this
    exact_mod_cast this
  obtain ⟨hNM, hcount⟩ := h2 l hlmax L K eL eK hL hK
  refine ⟨?_, fun w => ?_⟩
  · -- (i): Lemma 2.7, since `E/25 ≤ ⌊E/3⌋ = D`
    refine IsNMExt.mono hNM ?_
    have hD : (flE C n : ℝ) / 25 ≤ flD C n := by
      have h3 : flE C n < 3 * (flD C n + 1) := by unfold flD; omega
      have h3' : (flE C n : ℝ) < 3 * ((flD C n : ℝ) + 1) := by exact_mod_cast h3
      have : (4 : ℝ) ≤ flE C n := by exact_mod_cast hE4'
      linarith
    have : (1 - flC C n) * n = n - flC C n * n := by ring
    rw [this, flC_mul hn1]; linarith
  · -- (ii): `x` and `y` begin with `1` iff `Φ(x, y) ∈ ℛ₁`
    set R1 : Finset ((Bits (flN1 C n) × Bits (flR C n) × Bits (shN3 n)) ×
        (Bits (flN1 C n) × Bits (flR C n) × Bits (shN3 n))) :=
      (SigOne (flN1 C n) ×ˢ univ) ×ˢ (SigOne (flN1 C n) ×ˢ univ) with hR1
    have hn1 : 0 < flN1 C n := hr.trans_le hr1
    have hnn : 0 < n := by omega
    have hfirst : ∀ x : Bits n, FirstOne x ↔ FirstOne (seg x 0 (flN1 C n)) := by
      intro x
      have e : seg x 0 (flN1 C n) ⟨0, hn1⟩ = x ⟨0, hnn⟩ := by
        rw [seg_of_lt x _ (by simpa using hnn)]
        congr 1
      constructor
      · intro h _; exact e.trans (h hnn)
      · intro h _; exact e.symm.trans (h hn1)
    have hcardR : R1.card * 4 = 2 ^ (2 * flN1 C n + 2 * flR C n + 2 * shN3 n) := by
      have e1 := card_SigOne hn1
      rw [hR1, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_prod,
        card_bits, card_bits]
      calc _ = ((SigOne (flN1 C n)).card * 2) ^ 2 * (2 ^ flR C n * 2 ^ shN3 n) ^ 2 := by ring
        _ = _ := by rw [e1]; ring
    have hsum : (onePre (paperExtFlat F1 F2 n eL eK l) w).card = ∑ φ ∈ R1,
        (univ.filter fun p : Bits n × Bits n => paperPhiFlat n eL eK p.1 p.2 = φ ∧
          paperExtFlat F1 F2 n eL eK l p.1 p.2 = w).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Bits n × Bits n =>
        paperPhiFlat n eL eK p.1 p.2) (t := R1)]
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
    have h5 : flN1 C n + shN3 n + shN4 n + paperN5Flat C n = n := by unfold paperN5Flat; omega
    have key : (onePre (paperExtFlat F1 F2 n eL eK l) w).card * 2 ^ (l + 2) * 2 ^ (2 * flR C n) =
        2 ^ (2 * n) * 2 ^ (2 * flR C n) := by
      calc _ = (∑ φ ∈ R1, (univ.filter fun p : Bits n × Bits n =>
            paperPhiFlat n eL eK p.1 p.2 = φ ∧ paperExtFlat F1 F2 n eL eK l p.1 p.2 = w).card *
              2 ^ (2 * flR C n + l)) * 4 := by
            rw [hsum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun φ _ => ?_
            rw [pow_add, pow_add]; ring
        _ = (R1.card * 4) * 2 ^ (2 * shN4 n + 2 * paperN5Flat C n) := by
            rw [Finset.sum_congr rfl fun φ _ => hcount φ w, Finset.sum_const, smul_eq_mul]; ring
        _ = _ := by
            rw [hcardR, ← pow_add, ← pow_add]; congr 1; omega
    exact Nat.eq_of_mul_eq_mul_right (by positivity) key


end Explicit

end Cnmc
