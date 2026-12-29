/-
# The sampler for every function of (L2) (Theorem C.28(iii), Theorem 2.8(iii))

`Explicit/Sampler.lean` proves that `paperSamp` outputs a uniform pair when `F2` is the hash
`hashFam`. Here `F2` is any family with the properties of (L2), for instance the function that the
paper cites. The proof uses only the balance property of (L2): for every seed `v` and every `w`, the
set of the solutions `y₄` of (C3) has `2^{n₄-ℓ}` elements (`card_solSet_paperIE`). Step 3 of the
sampler is "pick `y₄` uniformly among the solutions of (C3)"; how to do this efficiently (Gaussian
elimination in the paper) is not stated here.
-/
import CnmcLean.Explicit.PrimeFree.Sampler

open Finset Filter

namespace Cnmc

namespace Explicit

variable {C cv αie Cie : ℝ} {n : ℕ} {L K : Type} [Field L] [Field K]

/-- For all large `n`, the balance property of (L2) holds for `IExt` with the parameters of
Definition C.27. The threshold depends on `F2` only through a bound on `F2.n₀`. -/
lemma ie_balanced (hcv : 0 < cv) (hai0 : 0 < αie) (hCie : 0 < Cie) (n0' : ℕ) :
    ∃ N0 : ℕ, ∀ F2 : IEFam αie Cie, F2.n₀ ≤ n0' → ∀ n : ℕ, N0 ≤ n → ∀ r o,
      (univ.filter fun x => F2.ext (shN4 n) (shEie cv αie Cie n) x r = o).card *
        2 ^ (shLmax (cv := cv) F2 n) = 2 ^ shN4 n := by
  have hρ : shρ = 1 / 200 := rfl
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (ev_lin ((n0' : ℝ) + 3) shρ (by rw [hρ]; norm_num))
  refine ⟨N0, fun F2 hF n hn => ?_⟩
  have h := hN0 n hn
  have hn3 : shρ * n - 1 < shN3 n := by
    have := Nat.lt_floor_add_one (shρ * n); unfold shN3; linarith
  have hn3' : ((n0' + 2 : ℕ) : ℝ) < shN3 n := by push_cast; linarith
  have hn4 : (shN4 n : ℝ) = 30 * shN3 n := by unfold shN4; push_cast; ring
  have hc0 : 0 < shCie cv αie Cie := by
    unfold shCie shμ
    rw [hρ]
    exact lt_min (by positivity) (div_pos (mul_pos (lt_min hcv (by norm_num)) (by norm_num))
      (by positivity))
  have hc1 : shCie cv αie Cie ≤ 15 * αie * shρ := min_le_left _ _
  have hn00 : (0 : ℝ) ≤ n0' := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at h; linarith
  refine (F2.spec (shN4 n) ?_ (shEie cv αie Cie n) ?_ ?_).2.2.2
  · have : n0' + 2 < shN3 n := by exact_mod_cast hn3'
    unfold shN4; omega
  · refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg ?_)
    calc shCie cv αie Cie * n ≤ 15 * αie * shρ * n := by gcongr
      _ = αie * (15 * (shρ * n)) := by ring
      _ < αie * shN4 n := by
          refine mul_lt_mul_of_pos_left ?_ hai0
          rw [hn4]; linarith
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by have := mul_pos hc0 hn0; linarith)

/-- The number of solutions `y₄` of (C3), `IExt_ℓ(y₄, v) = w`, is `2^{n₄-ℓ}`. -/
lemma card_solSet_paperIE (F2 : IEFam αie Cie) {l m : ℕ} (hl : l ≤ shLmax (cv := cv) F2 n)
    (hbal : ∀ r o, (univ.filter fun x => F2.ext (shN4 n) (shEie cv αie Cie n) x r = o).card *
        2 ^ (shLmax (cv := cv) F2 n) = 2 ^ shN4 n) (v : Bits m) (w : Bits l) :
    (solSet (paperIE (cv := cv) F2 n l) v w).card * 2 ^ l = 2 ^ shN4 n := by
  have h := truncE_fiber hl (E := F2.ext (shN4 n) (shEie cv αie Cie n))
    (fun r o => (hbal r o).trans (card_bits _).symm) (prefixBits v) w
  rw [card_bits] at h
  exact h

/-- **The sampler for any (L2).** If the balance property holds, the lengths of the blocks fit, and
some output ends with the bit `1` (for instance if the extractor has property (ii)), then the sampler
outputs a uniform pair of Theorem 2.8(ii). -/
theorem blkSamp_paperIE_uniform (F2 : IEFam αie Cie) {n1 r a l m : ℕ}
    (eL : Bits n1 ≃ L) (eK : Bits r ≃ K) (cb : Bits (shN3 n) → Bits (shN3 n) → Bits a → Bits m)
    (hbal : ∀ r o, (univ.filter fun x => F2.ext (shN4 n) (shEie cv αie Cie n) x r = o).card *
        2 ^ (shLmax (cv := cv) F2 n) = 2 ^ shN4 n)
    (hlay : n1 + shN3 n + shN4 n + r ≤ n) (hn1 : 0 < n1) (hr : 0 < r)
    (hone : ∃ x y : Bits n, ∀ h : 0 < l,
      blkExt eL eK cb (paperIE (cv := cv) F2 n l) x y ⟨l - 1, by omega⟩ = true) (w : Bits l) :
    ∃ h : (onePre (blkExt (n := n) eL eK cb (paperIE (cv := cv) F2 n l)) w).Nonempty,
      blkSamp eL eK cb (paperIE (cv := cv) F2 n l) w =
        Paper.unif (onePre (blkExt eL eK cb (paperIE (cv := cv) F2 n l)) w) h := by
  -- the output length is at most that of `IExt`, since otherwise the last bit is always `0`
  have hl : l ≤ shLmax (cv := cv) F2 n := by
    by_contra hcon
    obtain ⟨x, y, hxy⟩ := hone
    have h1 := hxy (by omega)
    have hlt : ¬ l - 1 < 3 * F2.seed (shN4 n) (shEie cv αie Cie n) / 10 := by
      unfold shLmax at hcon; omega
    simp only [blkExt, paperIE, prefixBits] at h1
    rw [dite_eq_right hlt] at h1
    exact Bool.false_ne_true h1
  have hM : ∀ (v : Bits m) w, (solSet (paperIE (cv := cv) F2 n l) v w).card = 2 ^ shN4 n / 2 ^ l :=
    fun v w => Nat.eq_div_of_mul_eq_left (by positivity) (card_solSet_paperIE F2 hl hbal v w)
  refine blkSamp_uniform eL eK cb _ hlay hn1 hr _ ?_ hM w
  rw [← hM (fun _ => false) w]
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have := card_solSet_paperIE F2 hl hbal (fun _ => false : Bits m) w
  rw [h0, zero_mul] at this
  exact (pow_pos (by norm_num : 0 < 2) _).ne this

end Explicit

end Cnmc
