/-
# The sampler of Theorem 2.8(iii) for the extractor without primes (Definition C.29)

`paperExtFlat` has the layout of `paperExt`, so it is `blkExt` for the lengths of Definition C.29,
and its sampler is `blkSamp` for the same lengths (`Explicit/Sampler.lean`).
-/
import CnmcLean.Explicit.PrimeFree.Layout
import CnmcLean.Explicit.Sampler

namespace Cnmc

namespace Explicit

variable {C cv αie Cie : ℝ} {n : ℕ} {L K : Type} [Field L] [Field K]

/-- `paperExtFlat` is `blkExt` for the lengths and functions of Definition C.29. -/
lemma paperExtFlat_eq_blk (F1 : CB17Fam C cv) (F2 : IEFam αie Cie) (eL : Bits (flN1 C n) ≃ L)
    (eK : Bits (flR C n) ≃ K) (l : ℕ) :
    paperExtFlat F1 F2 n eL eK l =
      blkExt eL eK (F1.cb (shN3 n) (flA C n) (flEcb C n)) (paperIE (cv := cv) F2 n l) := rfl

/-- **The sampler of Theorem 2.8(iii)** for the extractor `Ext♭` of Definition C.29 with output
length `ℓ`, on input `w`. -/
noncomputable def paperSampFlat (F1 : CB17Fam C cv) (F2 : IEFam αie Cie) (n : ℕ)
    (eL : Bits (flN1 C n) ≃ L) (eK : Bits (flR C n) ≃ K) (l : ℕ) (w : Bits l) :
    PMF (Bits n × Bits n) :=
  blkSamp eL eK (F1.cb (shN3 n) (flA C n) (flEcb C n)) (paperIE (cv := cv) F2 n l) w

/-- **Theorem 2.8(iii)** for `Ext♭` with `F2 = hashFam`: if the lengths of the blocks fit and some
output ends with the bit `1` (for instance if `Ext♭` has property (ii)), then the sampler outputs a
uniform pair of (ii). -/
theorem paperSampFlat_uniform (F1 : CB17Fam C cv) (KH : ℕ → Type) [∀ j, Field (KH j)]
    [∀ j, DecidableEq (KH j)] (eH : ∀ j, Bits (j + 1) ≃ KH j) (hH : ∀ j, XorAdd (eH j))
    (eL : Bits (flN1 C n) ≃ L) (eK : Bits (flR C n) ≃ K) (l : ℕ)
    (hlay : flN1 C n + shN3 n + shN4 n + flR C n ≤ n) (hr : 0 < flR C n) (hr1 : flR C n ≤ flN1 C n)
    (hone : ∃ x y : Bits n, ∀ h : 0 < l,
      paperExtFlat F1 (hashFam KH eH hH) n eL eK l x y ⟨l - 1, by omega⟩ = true) (w : Bits l) :
    ∃ h : (onePre (paperExtFlat F1 (hashFam KH eH hH) n eL eK l) w).Nonempty,
      paperSampFlat F1 (hashFam KH eH hH) n eL eK l w =
        Paper.unif (onePre (paperExtFlat F1 (hashFam KH eH hH) n eL eK l) w) h :=
  blkSamp_hash_uniform (eH _) eL eK _ hlay (by omega) hr
    (show 3 * (2 * (hashLen (shN4 n) (shEie cv (1 / 10) 12 n) + 1)) / 10 ≤
      hashLen (shN4 n) (shEie cv (1 / 10) 12 n) + 1 by omega) hone w

end Explicit

end Cnmc
