/-
# A concrete correlation breaker with advice

`acbBits t ℓ u m nX nY : Bits nX → Bits nY → (Fin ℓ → Bool) → Bits m` is `acb` (`ACB.lean`) with
bit strings and the (L2) hash `linHash` (`LinExt/Hash.lean`) for every extractor. The parameter
`u` sets the error: every hash has error `2^{-u}` and slack `u`.

Lengths. The state after the last half has `nqL (2ℓ) = 2(m + 3u + 1)` bits; going backwards, a
half that outputs `N` bits reads a state of
`nqL j = (1 + t)(16N + 90u + 30) + 4N + 21u + 8` bits (`nqL_succ`). In the half number `j`, with
`N = nqL (j + 1)`, the seeds have half-lengths `bE + 1 = N + 3u + 1`, `bC + 1 = 2(bE + 1) + 3u + 1`,
`bB + 1 = 2(bC + 1) + 3u + 1`, `bA + 1 = 2(bB + 1) + 3u + 1`:
`Slice(Q)` has `2(bA + 1)` bits, `r_0` has `2(bB + 1)`, `s_1` has `2(bC + 1)`, `r_1` has `2(bE + 1)`.
-/
import Pseudorandom.CB.ACB
import Pseudorandom.LinExt.Hash

open Finset Cnmc Cnmc.Explicit

namespace Prob

section Params

variable (t ℓ u m : ℕ)

/-- `nqR k`: the length of the state `k` halves before the end. -/
def nqR : ℕ → ℕ
  | 0 => 2 * (m + 3 * u + 1)
  | k + 1 => (1 + t) * (16 * nqR k + 90 * u + 30) + 4 * nqR k + 21 * u + 8

/-- The length of the state after `j` halves. -/
def nqL (j : ℕ) : ℕ := nqR t u m (2 * ℓ - j)

def bE (j : ℕ) : ℕ := nqL t ℓ u m (j + 1) + 3 * u
def bC (j : ℕ) : ℕ := 2 * (bE t ℓ u m j + 1) + 3 * u
def bB (j : ℕ) : ℕ := 2 * (bC t ℓ u m j + 1) + 3 * u
def bA (j : ℕ) : ℕ := 2 * (bB t ℓ u m j + 1) + 3 * u

lemma nqL_last : nqL t ℓ u m (2 * ℓ) = 2 * (m + 3 * u + 1) := by
  simp [nqL, nqR]

lemma nqL_succ {j : ℕ} (hj : j < 2 * ℓ) :
    nqL t ℓ u m j = (1 + t) * (16 * nqL t ℓ u m (j + 1) + 90 * u + 30) +
      4 * nqL t ℓ u m (j + 1) + 21 * u + 8 := by
  have e : 2 * ℓ - j = (2 * ℓ - (j + 1)) + 1 := by omega
  simp only [nqL, e, nqR]

lemma two_bA_le {j : ℕ} (hj : j < 2 * ℓ) : 2 * (bA t ℓ u m j + 1) ≤ nqL t ℓ u m j := by
  rw [nqL_succ t ℓ u m hj]; simp only [bA, bB, bC, bE]; nlinarith

lemma nqL_succ_le {j : ℕ} (hj : j < 2 * ℓ) : nqL t ℓ u m (j + 1) ≤ nqL t ℓ u m j := by
  rw [nqL_succ t ℓ u m hj]; nlinarith

lemma nqL_le_zero {j : ℕ} (hj : j ≤ 2 * ℓ) : nqL t ℓ u m j ≤ nqL t ℓ u m 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (nqL_succ_le t ℓ u m (by omega)).trans (ih (by omega))

lemma nqL_pos (j : ℕ) : 0 < nqL t ℓ u m j := by
  unfold nqL
  generalize 2 * ℓ - j = k
  cases k <;> simp [nqR] <;> omega

end Params

section Defs

variable (t ℓ u m nX nY : ℕ)

/-- `acbBits`: the correlation breaker with advice of `ACB.lean` with bit strings and the (L2)
hash. It is a correlation breaker for independent sources (Chattopadhyay's thesis, Ch. 3), not the
affine correlation breaker of [Li23, Theorem 3.7]: Lemma 5.1 applies it only to independent
sources. -/
noncomputable def acbBits (x : Bits nX) (y : Bits nY) (z : Fin ℓ → Bool) : Bits m :=
  acb (fun j => Bits (nqL t ℓ u m j)) (fun j => Bits (2 * (bA t ℓ u m j + 1)))
    (fun j => Bits (2 * (bB t ℓ u m j + 1))) (fun j => Bits (2 * (bC t ℓ u m j + 1)))
    (fun j => Bits (2 * (bE t ℓ u m j + 1)))
    (fun j => linHash nX (bA t ℓ u m j) (2 * (bB t ℓ u m j + 1)))
    (fun j => linHash (nqL t ℓ u m j) (bB t ℓ u m j) (2 * (bC t ℓ u m j + 1)))
    (fun j => linHash nX (bC t ℓ u m j) (2 * (bE t ℓ u m j + 1)))
    (fun j => linHash nY (bB t ℓ u m j) (nqL t ℓ u m (j + 1)))
    (fun j => linHash nY (bE t ℓ u m j) (nqL t ℓ u m (j + 1)))
    (fun j => prefixBits) prefixBits (linHash nX (m + 3 * u) m) prefixBits x y z

end Defs

section Spec

lemma card_bits (n : ℕ) : (Fintype.card (Bits n) : ℝ) = 2 ^ (n : ℝ) := by
  rw [Real.rpow_natCast]; simp [Fintype.card_fun]

lemma prefix_fibre {a n : ℕ} (h : a ≤ n) (r' : Bits a) :
    ((univ.filter fun q : Bits n => (prefixBits q : Bits a) = r').card : ℝ) *
      Fintype.card (Bits a) = Fintype.card (Bits n) := by
  have := card_prefix_fiber h r'
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact_mod_cast this

lemma IsSExt.mono_k {β σ ρ : Type*} [Fintype β] [Fintype σ] [Fintype ρ] [DecidableEq ρ]
    {E : β → σ → ρ} {k k' ε : ℝ} (h : IsSExt E k ε) (hk : k ≤ k') : IsSExt E k' ε :=
  fun PX h0 h1 h2 => h PX h0 h1 fun x =>
    (h2 x).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

/-- The hash with error `2^{-u}`, under `log n ≤ u` and `r + 3u ≤ b + 1`. -/
lemma hash_sext {n b r u : ℕ} (hb : b + 1 ≤ n) (hr : r + 3 * u ≤ b + 1)
    (hlog : Real.logb 2 n ≤ u) : IsSExt (linHash n b r) (r + 2 * u) ((2 : ℝ) ^ (-(u : ℝ))) := by
  have hl : Real.logb 2 (1 / (2 : ℝ) ^ (-(u : ℝ))) = u := by
    rw [Real.rpow_neg (by norm_num), one_div, inv_inv, Real.logb_rpow (by norm_num) (by norm_num)]
  refine (linHash_spec_log hb (by omega) (by positivity) ?_ ?_).1
  · rw [hl]
  · rw [hl]; push_cast
    have : ((r : ℕ) : ℝ) + 3 * u ≤ b + 1 := by exact_mod_cast hr
    linarith

variable {Ω α β ζ0 : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype ζ0] [DecidableEq ζ0] {t : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The concrete correlation breaker with advice, `t` copies.** With `A ↔ Z0 ↔ B`,
`H̃∞(xA(A) | Z0) ≥ kx0`, `yB(B)` `δ`-close to uniform given `Z0`, and advice `zi i ≠ z`: the output
is close to uniform given `Z0`, the outputs of all copies and all of `B`, with error
`9^ℓ (4·2^{-u} + 3δ)` (unnormalised). The conditions on `kx0` and `nY` are the entropy spent
along the chain. -/
theorem acbBits_spec (ℓ u m nX nY : ℕ) {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Ω → α}
    {B : Ω → β} {Z0 : Ω → ζ0} (hM : Markov P A Z0 B) (xA : α → Bits nX)
    (xAi : Fin t → α → Bits nX) (yB : β → Bits nY) (yBi : Fin t → β → Bits nY)
    (z : Fin ℓ → Bool) (zi : Fin t → Fin ℓ → Bool) (hz : ∀ i, zi i ≠ z) {δ kx0 : ℝ}
    (hlogX : Real.logb 2 nX ≤ u) (hlogY : Real.logb 2 nY ≤ u)
    (hX0n : nqL t ℓ u m 0 ≤ nX) (hY0n : nqL t ℓ u m 0 ≤ nY)
    (hX : CondMinEnt P (fun ω => xA (A ω)) Z0 kx0)
    (hY : dev P (fun ω => yB (B ω)) Z0 ≤ δ)
    (hkx0 : 2 + ∑ i ∈ range (2 * ℓ), (2 + 4 * t) * (2 * ((bB t ℓ u m i : ℝ) + 1)) + 6 * u +
      (1 + t) * m ≤ kx0)
    (hny : 3 + 2 * ∑ i ∈ range (2 * ℓ), ((1 + t) * (nqL t ℓ u m i : ℝ) +
      2 * (2 * ((bA t ℓ u m i : ℝ) + 1) + t * (2 * ((bA t ℓ u m i : ℝ) + 1))) +
      t * (nqL t ℓ u m (i + 1) : ℝ)) + 3 * u ≤ nY)
    (hsmall : 4 * 9 ^ ℓ * (δ + 2 * (2 : ℝ) ^ (-(u : ℝ)) * mass P) + δ ≤ mass P) :
    dev P (fun ω => acbBits t ℓ u m nX nY (xA (A ω)) (yB (B ω)) z)
      (fun ω => (Z0 ω, (fun i => acbBits t ℓ u m nX nY (xAi i (A ω)) (yBi i (B ω)) (zi i)),
        B ω)) ≤ 9 ^ ℓ * (4 * (2 : ℝ) ^ (-(u : ℝ)) * mass P + 3 * δ) := by
  -- notation for the parameters
  set mr : ℕ → ℝ := fun j => 2 * ((bB t ℓ u m j : ℝ) + 1) with hmrd
  set ms : ℕ → ℝ := fun j => 2 * ((bA t ℓ u m j : ℝ) + 1) with hmsd
  set nq : ℕ → ℝ := fun j => (nqL t ℓ u m j : ℝ) with hnqd
  set loss : ℕ → ℝ := fun i => (1 + t) * nq i + 2 * (ms i + t * ms i) + t * nq (i + 1)
    with hloss
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hmr0 : ∀ j, 0 ≤ mr j := fun j => by simp only [hmrd]; positivity
  have hms0 : ∀ j, 0 ≤ ms j := fun j => by simp only [hmsd]; positivity
  have hnq0 : ∀ j, 0 ≤ nq j := fun j => by simp only [hnqd]; positivity
  have hloss0 : ∀ j, 0 ≤ loss j := fun j => by
    simp only [hloss]; have := hnq0 j; have := hnq0 (j + 1); have := hms0 j; positivity
  have hpart : ∀ (f : ℕ → ℝ), (∀ i, 0 ≤ f i) → ∀ j < 2 * ℓ,
      ∑ i ∈ range j, f i + f j ≤ ∑ i ∈ range (2 * ℓ), f i := by
    intro f hf j hj
    rw [← sum_range_succ]
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => by simp at hi ⊢; omega) fun i _ _ => hf i
  have hpartX : ∀ j < 2 * ℓ, ∑ i ∈ range j, (2 + 4 * t) * mr i + (2 + 4 * t) * mr j ≤
      ∑ i ∈ range (2 * ℓ), (2 + 4 * t) * mr i := fun j hj =>
    hpart (fun i => (2 + 4 * t) * mr i) (fun i => by have := hmr0 i; positivity) j hj
  have hpartY : ∀ j < 2 * ℓ, ∑ i ∈ range j, loss i + loss j ≤ ∑ i ∈ range (2 * ℓ), loss i :=
    fun j hj => hpart loss hloss0 j hj
  have hkx0' : 2 + ∑ i ∈ range (2 * ℓ), (2 + 4 * t) * mr i + 6 * u + (1 + t) * m ≤ kx0 := hkx0
  have hny' : 3 + 2 * ∑ i ∈ range (2 * ℓ), loss i + 3 * u ≤ nY := hny
  have hNle : ∀ j < 2 * ℓ, nq (j + 1) ≤ loss j := by
    intro j hj
    have h1 : (nqL t ℓ u m (j + 1) : ℝ) ≤ nqL t ℓ u m j := by
      exact_mod_cast nqL_succ_le t ℓ u m hj
    simp only [hloss, hnqd]
    have := hms0 j; have := hnq0 (j + 1); have := hnq0 j
    nlinarith
  have hlogq : ∀ j ≤ 2 * ℓ, Real.logb 2 (nqL t ℓ u m j) ≤ u := by
    intro j hj
    refine le_trans (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) hlogX
    · exact_mod_cast nqL_pos t ℓ u m j
    · exact_mod_cast (nqL_le_zero t ℓ u m hj).trans hX0n
  have hbA : ∀ j < 2 * ℓ, 2 * (bA t ℓ u m j + 1) ≤ nqL t ℓ u m 0 := fun j hj =>
    (two_bA_le t ℓ u m hj).trans (nqL_le_zero t ℓ u m hj.le)
  have hlast : 2 * (m + 3 * u + 1) ≤ nqL t ℓ u m 0 := by
    have := nqL_le_zero t ℓ u m (le_refl (2 * ℓ)); rw [nqL_last] at this; exact this
  have he : (0 : ℝ) ≤ (2 : ℝ) ^ (-(u : ℝ)) := by positivity
  have hδ0 : 0 ≤ δ := (dev_nonneg _ _ _).trans hY
  have hM0 : 0 ≤ mass P := mass_nonneg hP
  have h9 : (1 : ℝ) ≤ 9 ^ ℓ := one_le_pow₀ (by norm_num)
  have h39 : (3 : ℝ) ^ (2 * ℓ) = 9 ^ ℓ := by rw [pow_mul]; norm_num
  have key := acb_spec (Qt := fun j => Bits (nqL t ℓ u m j))
    (σt := fun j => Bits (2 * (bA t ℓ u m j + 1))) (ρt := fun j => Bits (2 * (bB t ℓ u m j + 1)))
    (σ1t := fun j => Bits (2 * (bC t ℓ u m j + 1)))
    (ρ1t := fun j => Bits (2 * (bE t ℓ u m j + 1)))
    (Ew := fun j => linHash nX (bA t ℓ u m j) (2 * (bB t ℓ u m j + 1)))
    (Eq := fun j => linHash (nqL t ℓ u m j) (bB t ℓ u m j) (2 * (bC t ℓ u m j + 1)))
    (Ew1 := fun j => linHash nX (bC t ℓ u m j) (2 * (bE t ℓ u m j + 1)))
    (Ey := fun j => linHash nY (bB t ℓ u m j) (nqL t ℓ u m (j + 1)))
    (Ey1 := fun j => linHash nY (bE t ℓ u m j) (nqL t ℓ u m (j + 1)))
    (sl := fun j => prefixBits) (init := prefixBits) (Ef := linHash nX (m + 3 * u) m)
    (kw := fun j => mr j + 2 * u) (kq := fun j => 2 * ((bC t ℓ u m j : ℝ) + 1) + 2 * u)
    (kyE := fun j => nq (j + 1) + 2 * u) (mr := mr) (ms := ms) (nq := nq)
    (kx := fun j => kx0 - 1 - ∑ i ∈ range j, (2 + 4 * t) * mr i)
    (ky := fun j => nY - 2 - ∑ i ∈ range j, loss i)
    (ε := (2 : ℝ) ^ (-(u : ℝ))) (s0 := u) (δ := δ) (kx0 := kx0) (ny := nY) (kf := m + 2 * u)
    (mf := m)
    hP hM xA xAi yB yBi z zi hz he
    (fun j hj => by
      have h := hash_sext (n := nX) (b := bA t ℓ u m j) (r := 2 * (bB t ℓ u m j + 1)) (u := u)
        (by have := hbA j hj; omega) (by simp only [bA]; omega) hlogX
      simpa [hmrd] using h)
    (fun j hj => by
      have h := hash_sext (n := nqL t ℓ u m j) (b := bB t ℓ u m j)
        (r := 2 * (bC t ℓ u m j + 1)) (u := u)
        (by have := two_bA_le t ℓ u m hj; simp only [bA] at this ⊢; omega)
        (by simp only [bB]; omega) (hlogq j hj.le)
      simpa using h)
    (fun j hj => by
      have h := hash_sext (n := nX) (b := bC t ℓ u m j) (r := 2 * (bE t ℓ u m j + 1)) (u := u)
        (by have := hbA j hj; simp only [bA, bB] at this ⊢; omega) (by simp only [bC]; omega)
        hlogX
      refine h.mono_k ?_
      simp only [hmrd]; push_cast
      have : (bE t ℓ u m j : ℝ) ≤ bB t ℓ u m j := by
        exact_mod_cast (show bE t ℓ u m j ≤ bB t ℓ u m j by simp only [bB, bC]; omega)
      linarith)
    (fun j hj => by
      have h := hash_sext (n := nY) (b := bB t ℓ u m j) (r := nqL t ℓ u m (j + 1)) (u := u)
        (by have := hbA j hj; simp only [bA] at this; omega)
        (by simp only [bB, bC, bE]; omega) hlogY
      simpa [hnqd] using h)
    (fun j hj => by
      have h := hash_sext (n := nY) (b := bE t ℓ u m j) (r := nqL t ℓ u m (j + 1)) (u := u)
        (by have := hbA j hj; simp only [bA, bB, bC] at this; omega)
        (by simp only [bE]; omega) hlogY
      simpa [hnqd] using h)
    (by
      have h := hash_sext (n := nX) (b := m + 3 * u) (r := m) (u := u) (by omega) (by omega)
        hlogX
      simpa using h)
    prefixBits (fun j hj => prefix_fibre (two_bA_le t ℓ u m hj)) (prefix_fibre hY0n)
    (prefix_fibre (by rw [nqL_last]))
    (fun j _ => by rw [card_bits]; simp [hmrd])
    (fun j _ => by rw [card_bits]; simp [hmsd])
    (fun j _ => by
      rw [card_bits]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      simp only [hmrd]; push_cast
      have : (bE t ℓ u m j : ℝ) ≤ bB t ℓ u m j := by
        exact_mod_cast (show bE t ℓ u m j ≤ bB t ℓ u m j by simp only [bB, bC]; omega)
      linarith)
    (fun j _ => by
      rw [card_bits]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      simp only [hmsd]; push_cast
      have : (bC t ℓ u m j : ℝ) ≤ bA t ℓ u m j := by
        exact_mod_cast (show bC t ℓ u m j ≤ bA t ℓ u m j by simp only [bA, bB]; omega)
      linarith)
    (fun j _ => by rw [card_bits])
    (card_bits nY) (card_bits m).le
    (fun j _ => hmr0 j) (fun j _ => hms0 j) (fun j _ => hnq0 j) hX hY
    (fun j hj => by
      have h3 : (3 : ℝ) ^ j ≤ 9 ^ ℓ := by
        rw [← h39]; exact pow_le_pow_right₀ (by norm_num) hj.le
      have h30 : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
      have hx : 0 ≤ ((2 : ℝ) ^ (-(u : ℝ)) + 2 ^ (-(u : ℝ))) * mass P := by positivity
      nlinarith)
    (by
      have h1 : 0 ≤ δ + 2 * (2 : ℝ) ^ (-(u : ℝ)) * mass P := by positivity
      have h2 : 4 * (δ + 2 * (2 : ℝ) ^ (-(u : ℝ)) * mass P) ≤
          4 * 9 ^ ℓ * (δ + 2 * (2 : ℝ) ^ (-(u : ℝ)) * mass P) := by nlinarith
      have h3 : 0 ≤ (2 : ℝ) ^ (-(u : ℝ)) * mass P := by positivity
      linarith)
    (by simp) (by simp)
    (fun j hj => by
      show kx0 - 1 - ∑ i ∈ range (j + 1), (2 + 4 * t) * mr i ≤
        kx0 - 1 - ∑ i ∈ range j, (2 + 4 * t) * mr i - (2 * mr j + 4 * t * mr j)
      rw [sum_range_succ]
      have : (2 + 4 * t) * mr j = 2 * mr j + 4 * t * mr j := by ring
      linarith)
    (fun j hj => by
      show (nY : ℝ) - 2 - ∑ i ∈ range (j + 1), loss i ≤ nY - 2 - ∑ i ∈ range j, loss i - loss j
      rw [sum_range_succ]; linarith)
    (fun j hj => by
      show mr j + 2 * u + u ≤ kx0 - 1 - ∑ i ∈ range j, (2 + 4 * t) * mr i -
        (mr j + 2 * t * mr j) - 1
      have h1 := hpartX j hj
      have h2 := hmr0 j
      have h3 : 0 ≤ t * mr j := mul_nonneg ht (hmr0 j)
      have h4 : (0 : ℝ) ≤ (1 + t) * m := by positivity
      have h5 : (2 + 4 * t) * mr j = 2 * mr j + 4 * (t * mr j) := by ring
      have h6 : 2 * t * mr j = 2 * (t * mr j) := by ring
      linarith)
    (fun j hj => by
      have e := nqL_succ t ℓ u m hj
      have e' : (nqL t ℓ u m j : ℝ) = (1 + t) * (16 * (nqL t ℓ u m (j + 1) : ℝ) + 90 * u + 30) +
          4 * (nqL t ℓ u m (j + 1) : ℝ) + 21 * u + 8 := by exact_mod_cast e
      simp only [hmsd, hnqd, e', bA, bB, bC, bE]; push_cast; ring_nf; linarith)
    (fun j hj => by
      show nq (j + 1) + 2 * u + u ≤ nY - 2 - ∑ i ∈ range j, loss i - loss j - 1
      have h1 := hpartY j hj
      have h2 := hNle j hj
      have h3 : 0 ≤ ∑ i ∈ range (2 * ℓ), loss i := sum_nonneg fun i _ => hloss0 i
      have h4 := hloss0 j
      have h5 : 0 ≤ ∑ i ∈ range j, loss i := sum_nonneg fun i _ => hloss0 i
      have h6 := hny'
      linarith)
    (by
      show (m : ℝ) + 2 * u + u ≤ kx0 - 1 - ∑ i ∈ range (2 * ℓ), (2 + 4 * t) * mr i - t * m
      have h1 : (1 + t) * (m : ℝ) = m + t * m := by ring
      linarith)
  refine key.trans ?_
  rw [h39]
  have hx : 0 ≤ (2 : ℝ) ^ (-(u : ℝ)) * mass P := by positivity
  nlinarith

end Spec

end Prob
