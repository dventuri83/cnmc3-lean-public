/-
# The (L2) hash extractor as a linear strong seeded extractor for the toolkit

`seededHash e n r : Bits n → Bits (2b) → Bits r` (proved in `CnmcLean.Explicit.SeededExt`) is
* a strong seeded `(k, ε)`-extractor whenever `2^r (2^{-k} + n 2^{-b}) ≤ (2ε)^2` (`isSExt_hash`),
* linear over `𝔽₂` for each seed (`hash_xor`), which [CL22, Lemma 3.13] requires,
* with all fibres of the same size.
-/
import CnmcLean.Explicit.SeededExt
import Pseudorandom.Prob.Ext

open Finset Cnmc Cnmc.Explicit

namespace Prob

/-- The bitwise xor of two strings. -/
def xorB {m : ℕ} (u v : Bits m) : Bits m := fun i => xor (u i) (v i)

lemma isSExt_of_isSeededExt {B R O : Type*} [Fintype B] [DecidableEq B] [Fintype R]
    [Fintype O] [DecidableEq O] {E : B → R → O} {k ε : ℝ} (h : IsSeededExt E k ε) :
    IsSExt E k ε :=
  fun PX h0 h1 hk => h ⟨PX, h0, h1⟩ hk

section Linear

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma ite_xor_char2 [CharP K 2] (a b : Bool) :
    (if xor a b then (1 : K) else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]

lemma bitPoly_xor [CharP K 2] {m : ℕ} (x x' : Bits m) :
    (bitPoly (xorB x x') : Polynomial K) = bitPoly x + bitPoly x' := by
  unfold bitPoly xorB
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [ite_xor_char2, map_add]

end Linear

lemma prefixBits_xor {m d : ℕ} (u v : Bits m) :
    (prefixBits (xorB u v) : Bits d) = xorB (prefixBits u) (prefixBits v) := by
  funext i; unfold prefixBits xorB; by_cases h : i.val < m <;> simp [h]

lemma splitBits_xor {n a b : ℕ} (h : n = a + b) (x x' : Bits n) :
    splitBits a b h (xorB x x') =
      (xorB (splitBits a b h x).1 (splitBits a b h x').1,
        xorB (splitBits a b h x).2 (splitBits a b h x').2) := by
  ext i
  · simp only [splitBits_fst, xorB]
  · simp only [splitBits_snd, xorB]

/-- For a fixed seed, `seededHash` is linear over `𝔽₂`. -/
lemma hash_xor {K : Type} [Field K] [DecidableEq K] {b : ℕ} {e : Bits b ≃ K} (he : XorAdd e)
    (n r : ℕ) (x x' : Bits n) (s : Bits (2 * b)) :
    seededHash e n r (xorB x x') s = xorB (seededHash e n r x s) (seededHash e n r x' s) := by
  have := he.charP
  unfold seededHash
  split_ifs with hb
  · let _ : Fintype K := Fintype.ofEquiv _ e
    simp only [hashExt, hashK, splitBits_xor]
    rw [← prefixBits_xor]
    congr 1
    rw [Equiv.symm_apply_eq]
    have hx : ∀ p q : Bits b, e (xorB p q) = e p + e q := fun p q => he p q
    rw [hx, hx, Equiv.apply_symm_apply, Equiv.apply_symm_apply, bitPoly_xor, Polynomial.eval_add]
    ring
  · funext i; simp [xorB]

/-! ### The family, with one field `𝔽_{2^{b+1}}` chosen for each `b` -/

/-- A field with `2^{b+1}` elements whose sum is the bitwise xor (`encodings_exist`). -/
def HField (b : ℕ) : Type := (encodings_exist (a := b + 1) b.succ_ne_zero).choose

noncomputable instance (b : ℕ) : Field (HField b) :=
  (encodings_exist (a := b + 1) b.succ_ne_zero).choose_spec.choose

noncomputable instance (b : ℕ) : DecidableEq (HField b) := Classical.decEq _

/-- Its encoding by strings. -/
noncomputable def hEnc (b : ℕ) : Bits (b + 1) ≃ HField b :=
  (encodings_exist (a := b + 1) b.succ_ne_zero).choose_spec.choose_spec.choose

lemma hEnc_xor (b : ℕ) : XorAdd (hEnc b) :=
  (encodings_exist (a := b + 1) b.succ_ne_zero).choose_spec.choose_spec.choose_spec

/-- The linear seeded extractor: input `n` bits, seed `2(b+1)` bits, output `r` bits. -/
noncomputable def linHash (n b r : ℕ) : Bits n → Bits (2 * (b + 1)) → Bits r :=
  seededHash (hEnc b) n r

lemma linHash_xor (n b r : ℕ) (x x' : Bits n) (s : Bits (2 * (b + 1))) :
    linHash n b r (xorB x x') s = xorB (linHash n b r x s) (linHash n b r x' s) :=
  hash_xor (hEnc_xor b) n r x x' s

/-- `linHash` is a strong seeded extractor with equal fibres. -/
lemma linHash_spec {n b r : ℕ} {k ε : ℝ} (hb : b + 1 ≤ n) (hr : r ≤ b + 1) (hε : 0 ≤ ε)
    (h : (2 : ℝ) ^ (r : ℝ) * ((2 : ℝ) ^ (-k) + n * (2 : ℝ) ^ (-((b + 1 : ℕ) : ℝ))) ≤ (2 * ε) ^ 2) :
    IsSExt (linHash n b r) k ε ∧
      ∀ s z, (univ.filter fun x => linHash n b r x s = z).card * 2 ^ r = 2 ^ n := by
  obtain ⟨h1, h2⟩ := seededHash_spec (hEnc b) (hEnc_xor b) hb hr hε h
  exact ⟨isSExt_of_isSeededExt h1, h2⟩

/-- The same, with the conditions written with logarithms:
`k ≥ r + 2 log(1/ε)` and `b + 1 ≥ r + log n + 2 log(1/ε)`. -/
lemma linHash_spec_log {n b r : ℕ} {k ε : ℝ} (hb : b + 1 ≤ n) (hr : r ≤ b + 1) (hε : 0 < ε)
    (hk : r + 2 * Real.logb 2 (1 / ε) ≤ k)
    (hbl : r + Real.logb 2 n + 2 * Real.logb 2 (1 / ε) ≤ (b + 1 : ℕ)) :
    IsSExt (linHash n b r) k ε ∧
      ∀ s z, (univ.filter fun x => linHash n b r x s = z).card * 2 ^ r = 2 ^ n := by
  refine linHash_spec hb hr hε.le ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hε2 : (2 : ℝ) ^ (2 * Real.logb 2 (1 / ε)) = 1 / ε ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (by positivity)]
    norm_num
  have hn2 : (2 : ℝ) ^ Real.logb 2 n = n := Real.rpow_logb (by norm_num) (by norm_num) hn
  -- `2^r 2^{-k} ≤ ε²`
  have e1 : (2 : ℝ) ^ (r : ℝ) * (2 : ℝ) ^ (-k) ≤ ε ^ 2 := by
    rw [← Real.rpow_add (by norm_num)]
    calc (2 : ℝ) ^ ((r : ℝ) + -k) ≤ 2 ^ (-(2 * Real.logb 2 (1 / ε))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ε ^ 2 := by rw [Real.rpow_neg (by norm_num), hε2]; field_simp
  -- `2^r n 2^{-(b+1)} ≤ ε²`
  have e2 : (2 : ℝ) ^ (r : ℝ) * (n * (2 : ℝ) ^ (-((b + 1 : ℕ) : ℝ))) ≤ ε ^ 2 := by
    rw [← hn2, mul_comm _ ((2 : ℝ) ^ (-((b + 1 : ℕ) : ℝ))), ← mul_assoc, ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]
    calc (2 : ℝ) ^ ((r : ℝ) + -((b + 1 : ℕ) : ℝ) + Real.logb 2 n) ≤
          2 ^ (-(2 * Real.logb 2 (1 / ε))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ε ^ 2 := by rw [Real.rpow_neg (by norm_num), hε2]; field_simp
  nlinarith

end Prob
