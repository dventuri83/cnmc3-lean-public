/-
# The explicit somewhere condenser: primes, lengths and entropies

`lvA L i` is the bit length of a coordinate at level `i` (`a₀ = ⌈L/3⌉`, `a_{i+1} = ⌈(2a_i+2)/3⌉`),
`lvQ L i` the smallest prime above `2^{lvA L i}` (at most `2^{lvA L i + 1}` by Bertrand), and
`lvK γ k₀ i` the entropy schedule `k_{i+1} = ⌊γ k_i⌋` with `γ = 2/(3 - η)`, `η` the exponent of the
incidence theorem. `condRow δ L I s x` is the row `s` of the condenser with `I + 1` levels, as a bit
string of length `2(lvA L I + 1)`.

`cond_rate`: if `0.95 ≤ δ g^{I+1} ≤ 1 - β/2` (`g = 3/(3-η)`) and `L` is large, a source of
min-entropy `⌊δL⌋` (given `Z`) becomes a somewhere source of rate `0.9`, with error
`2^{-Ω(L)}`. This is [Zuckerman07, Thm. 3.2] / [Li23, Thm. 2.22] for the condenser of
[Zuckerman07, Sec. 8.1], in conditional form.
-/
import Pseudorandom.Condenser.Iter

open Finset

namespace Prob

open Cnmc Cnmc.Explicit

lemma ST_eps_le (β : ℝ) : ST_prime_field_eps β ≤ 1 / 100 := by
  have := ntlSGeps β
  unfold ST_prime_field_eps ST_prime_field_eps₂ ST_prime_field_eps₃ SG_eps SG_eps₂
  linarith

/-! ### Primes -/

lemma exists_prime_gt (a : ℕ) : ∃ p, 2 ^ a < p ∧ p.Prime := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (2 ^ a + 1)
  exact ⟨p, hp1, hp2⟩

open Classical in
/-- The smallest prime above `2^a`. -/
noncomputable def nextPrime (a : ℕ) : ℕ := Nat.find (exists_prime_gt a)

lemma nextPrime_spec (a : ℕ) : 2 ^ a < nextPrime a ∧ (nextPrime a).Prime := by
  classical exact Nat.find_spec (exists_prime_gt a)

lemma nextPrime_le (a : ℕ) : nextPrime a ≤ 2 ^ (a + 1) := by
  classical
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ a) (by positivity)
  exact (Nat.find_min' (exists_prime_gt a) ⟨h1, hp⟩).trans (by rw [pow_succ]; linarith)

/-! ### Lengths -/

/-- The bit length of a coordinate at level `i`. -/
def lvA (L : ℕ) : ℕ → ℕ
  | 0 => (L + 2) / 3
  | i + 1 => (2 * lvA L i + 4) / 3

/-- The prime of level `i`. -/
noncomputable def lvQ (L i : ℕ) : ℕ := nextPrime (lvA L i)

lemma lvQ_prime (L i : ℕ) : (lvQ L i).Prime := (nextPrime_spec _).2

lemma lvQ_gt (L i : ℕ) : 2 ^ lvA L i < lvQ L i := (nextPrime_spec _).1

lemma lvQ_le (L i : ℕ) : lvQ L i ≤ 2 ^ (lvA L i + 1) := nextPrime_le _

lemma lvQ_zero (L : ℕ) : 2 ^ L ≤ lvQ L 0 ^ 3 := by
  calc 2 ^ L ≤ 2 ^ (3 * lvA L 0) := Nat.pow_le_pow_right (by norm_num) (by simp only [lvA]; omega)
    _ = (2 ^ lvA L 0) ^ 3 := by rw [← pow_mul, mul_comm]
    _ ≤ lvQ L 0 ^ 3 := Nat.pow_le_pow_left (lvQ_gt L 0).le 3

lemma lvQ_succ (L i : ℕ) : lvQ L i ^ 2 ≤ lvQ L (i + 1) ^ 3 := by
  calc lvQ L i ^ 2 ≤ (2 ^ (lvA L i + 1)) ^ 2 := Nat.pow_le_pow_left (lvQ_le L i) 2
    _ = 2 ^ (2 * lvA L i + 2) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (3 * lvA L (i + 1)) := Nat.pow_le_pow_right (by norm_num) (by simp only [lvA]; omega)
    _ = (2 ^ lvA L (i + 1)) ^ 3 := by rw [← pow_mul, mul_comm]
    _ ≤ lvQ L (i + 1) ^ 3 := Nat.pow_le_pow_left (lvQ_gt L (i + 1)).le 3

lemma lvA_ge (L i : ℕ) : ((2 : ℝ) / 3) ^ i * (L / 3) ≤ lvA L i := by
  induction i with
  | zero =>
    simp only [pow_zero, one_mul, lvA]
    have : L ≤ 3 * ((L + 2) / 3) := by omega
    have : (L : ℝ) ≤ 3 * (((L + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  | succ i ih =>
    simp only [lvA]
    have h : 2 * lvA L i ≤ 3 * ((2 * lvA L i + 4) / 3) := by omega
    have h' : 2 * (lvA L i : ℝ) ≤ 3 * (((2 * lvA L i + 4) / 3 : ℕ) : ℝ) := by exact_mod_cast h
    rw [pow_succ]; nlinarith

lemma lvA_le (L i : ℕ) : (lvA L i : ℝ) ≤ ((2 : ℝ) / 3) ^ i * (L / 3) + 4 := by
  induction i with
  | zero =>
    simp only [pow_zero, one_mul, lvA]
    have : 3 * ((L + 2) / 3) ≤ L + 2 := Nat.mul_div_le _ _
    have : 3 * (((L + 2) / 3 : ℕ) : ℝ) ≤ L + 2 := by exact_mod_cast this
    linarith
  | succ i ih =>
    simp only [lvA]
    have h : 3 * ((2 * lvA L i + 4) / 3) ≤ 2 * lvA L i + 4 := Nat.mul_div_le _ _
    have h' : 3 * (((2 * lvA L i + 4) / 3 : ℕ) : ℝ) ≤ 2 * lvA L i + 4 := by exact_mod_cast h
    rw [pow_succ]; nlinarith

/-! ### Entropies -/

/-- The entropy schedule `k_{i+1} = ⌊γ k_i⌋`. -/
noncomputable def lvK (γ : ℝ) (k0 : ℕ) : ℕ → ℕ
  | 0 => k0
  | i + 1 => ⌊γ * lvK γ k0 i⌋₊

lemma lvK_succ_le {γ : ℝ} (hγ : 0 ≤ γ) (k0 i : ℕ) :
    (lvK γ k0 (i + 1) : ℝ) ≤ γ * lvK γ k0 i := by
  simp only [lvK]; exact Nat.floor_le (by positivity)

lemma lvK_le {γ : ℝ} (hγ : 0 ≤ γ) (k0 i : ℕ) : (lvK γ k0 i : ℝ) ≤ γ ^ i * k0 := by
  induction i with
  | zero => simp [lvK]
  | succ i ih =>
    refine (lvK_succ_le hγ k0 i).trans ?_
    rw [pow_succ]; nlinarith

lemma lvK_ge {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 3 / 4) (k0 i : ℕ) :
    γ ^ i * k0 - 4 ≤ lvK γ k0 i := by
  induction i with
  | zero => simp [lvK]
  | succ i ih =>
    simp only [lvK]
    have h1 := Nat.lt_floor_add_one (γ * lvK γ k0 i)
    rw [pow_succ]; nlinarith

/-! ### The rows as bit strings -/

/-- `v mod 2^M` as an `M`-bit string; injective below `2^M`. -/
def bitsOf (M v : ℕ) : Bits M :=
  fun j => finTwoEquiv ((finFunctionFinEquiv.symm
    (⟨v % 2 ^ M, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ M))) j)

lemma bitsOf_injOn {M v v' : ℕ} (hv : v < 2 ^ M) (hv' : v' < 2 ^ M) (h : bitsOf M v = bitsOf M v') :
    v = v' := by
  have : (finFunctionFinEquiv.symm (⟨v % 2 ^ M, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ M))) =
      finFunctionFinEquiv.symm (⟨v' % 2 ^ M, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ M)) := by
    funext j; exact finTwoEquiv.injective (congrFun h j)
  have := congrArg Fin.val (finFunctionFinEquiv.symm.injective this)
  simpa [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv'] using this

/-- **The explicit somewhere condenser**: row `s` after `I + 1` levels. -/
noncomputable def condRow (L I : ℕ) (s : Fin (I + 1) → Bool) (x : Bits L) :
    Bits (2 * (lvA L I + 1)) :=
  bitsOf (2 * (lvA L I + 1)) (valPair (lvQ L I) (outRow (lvQ L) I s x))

/-! ### The rate theorem -/

variable {Ω ζ : Type} [Fintype Ω] [Fintype ζ] [DecidableEq ζ]

lemma two_rpow_nat (n : ℕ) : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm

set_option maxHeartbeats 1000000 in
/-- **The somewhere condenser, rate `δ → 0.9`.** Let `η` be the exponent of the incidence theorem
for `β` and `g = 3/(3-η)`; let `0.95 ≤ δ g^{I+1} ≤ 1 - β/2`, `β ≤ δ`, `β ≤ 1`, and let
`λ = (2/3)^{I+1} L` satisfy `λ ≥ 280` and `δλ ≥ 20`. If `R` has probability at most
`2^{-⌊δL⌋} w(z)` in every fibre `Z = z` (with `w` bounding the fibre masses), then a selector `G`
picks a row of rate `0.9` (probability at most `2^{-0.9 M} w(z)`, `M` the row length), except on a
set of mass at most `(I+1) 2^I C 2^{-(η/2)(δλ - 5)} Σ_z w(z)`. -/
theorem cond_rate {δ β : ℝ} (hβ : 0 < β) (hβδ : β ≤ δ) (hβ1 : β ≤ 1) (I L : ℕ)
    (hI1 : 19 / 20 ≤ δ * (3 / (3 - ST_prime_field_eps β)) ^ (I + 1))
    (hI2 : δ * (3 / (3 - ST_prime_field_eps β)) ^ (I + 1) ≤ 1 - β / 2)
    (hL : 280 ≤ ((2 : ℝ) / 3) ^ (I + 1) * L) (hLδ : 20 ≤ δ * (((2 : ℝ) / 3) ^ (I + 1) * L))
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (R : Ω → Bits L) (Z : Ω → ζ) (w : ζ → ℝ)
    (hw : ∀ z, law P Z z ≤ w z)
    (hR : ∀ x z, law P (fun ω => (R ω, Z ω)) (x, z) ≤ (2 : ℝ) ^ (-(⌊δ * L⌋₊ : ℝ)) * w z) :
    ∃ G : Bits L → ζ → Option (Fin (I + 1) → Bool),
      (∀ s u z, law (fib P (fun ω => G (R ω) (Z ω)) (some s))
        (fun ω => (condRow L I s (R ω), Z ω)) (u, z) ≤
          (2 : ℝ) ^ (-((9 / 10 : ℝ) * (2 * ((lvA L I : ℝ) + 1)))) * w z) ∧
      mass (fib P (fun ω => G (R ω) (Z ω)) none) ≤
        (I + 1) * 2 ^ I * ST_C * (2 : ℝ) ^ (-(ST_prime_field_eps β / 2 *
          (δ * (((2 : ℝ) / 3) ^ (I + 1) * L) - 5))) * ∑ z, w z := by
  set η := ST_prime_field_eps β with hηd
  have hη0 : 0 < η := pos_ST_prime_field_eps β hβ
  have hη1 : η ≤ 1 / 100 := ST_eps_le β
  set g : ℝ := 3 / (3 - η) with hgd
  set γ : ℝ := 2 / (3 - η) with hγd
  have h3η : 0 < 3 - η := by linarith
  have hγg : γ = 2 / 3 * g := by rw [hγd, hgd]; field_simp
  have hg1 : 1 ≤ g := by rw [hgd, le_div_iff₀ h3η]; linarith
  have hγ0 : 0 ≤ γ := by positivity
  have hγ34 : γ ≤ 3 / 4 := by rw [hγd, div_le_iff₀ h3η]; linarith
  set lam : ℝ := ((2 : ℝ) / 3) ^ (I + 1) * L with hlam
  have hδ0 : 0 < δ := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ lam by positivity]
  have hδL : 0 ≤ δ * L := by positivity
  set k0 : ℕ := ⌊δ * L⌋₊ with hk0d
  have hk0 : δ * L - 1 ≤ k0 ∧ (k0 : ℝ) ≤ δ * L :=
    ⟨by have := Nat.lt_floor_add_one (δ * L); linarith, Nat.floor_le hδL⟩
  set k : ℕ → ℕ := lvK γ k0 with hkd
  have hp : ∀ j, (0 : ℝ) ≤ ((2 : ℝ) / 3) ^ j := fun j => by positivity
  have hp1 : ∀ j, ((2 : ℝ) / 3) ^ j ≤ 1 := fun j => pow_le_one₀ (by norm_num) (by norm_num)
  have hγj : ∀ j, γ ^ j = ((2 : ℝ) / 3) ^ j * g ^ j := fun j => by rw [hγg, mul_pow]
  have kup : ∀ j, (k j : ℝ) ≤ ((2 : ℝ) / 3) ^ j * g ^ j * (δ * L) := fun j => by
    have := lvK_le hγ0 k0 j; rw [hγj] at this
    have h2 : ((2 : ℝ) / 3) ^ j * g ^ j * k0 ≤ ((2 : ℝ) / 3) ^ j * g ^ j * (δ * L) :=
      mul_le_mul_of_nonneg_left hk0.2 (by have := hp j; positivity)
    linarith
  have klo : ∀ j, ((2 : ℝ) / 3) ^ j * g ^ j * (δ * L - 1) - 4 ≤ k j := fun j => by
    have := lvK_ge hγ0 hγ34 k0 j; rw [hγj] at this
    have h2 : ((2 : ℝ) / 3) ^ j * g ^ j * (δ * L - 1) ≤ ((2 : ℝ) / 3) ^ j * g ^ j * k0 :=
      mul_le_mul_of_nonneg_left hk0.1 (by have := hp j; positivity)
    linarith
  -- for `i ≤ I`
  have hpI : ∀ i ≤ I, ((2 : ℝ) / 3) ^ (I + 1) ≤ ((2 : ℝ) / 3) ^ (i + 1) := fun i hi =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hgI : ∀ i ≤ I, g ^ (i + 1) ≤ g ^ (I + 1) := fun i hi => pow_le_pow_right₀ hg1 (by omega)
  have hg1' : ∀ j, 1 ≤ g ^ j := fun j => one_le_pow₀ hg1
  have klo' : ∀ i ≤ I, δ * lam - 5 ≤ k (i + 1) := by
    intro i hi
    have h1 := klo (i + 1)
    have h2 : ((2 : ℝ) / 3) ^ (i + 1) * (δ * L - 1) ≤
        ((2 : ℝ) / 3) ^ (i + 1) * g ^ (i + 1) * (δ * L - 1) := by
      have : 0 ≤ δ * L - 1 := by
        have : lam ≤ L := by rw [hlam]; nlinarith [hp1 (I + 1), (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
        nlinarith
      have hx : 0 ≤ ((2 : ℝ) / 3) ^ (i + 1) * (δ * L - 1) := mul_nonneg (hp _) this
      calc ((2 : ℝ) / 3) ^ (i + 1) * (δ * L - 1) = ((2 : ℝ) / 3) ^ (i + 1) * (δ * L - 1) * 1 := by
            ring
        _ ≤ ((2 : ℝ) / 3) ^ (i + 1) * (δ * L - 1) * g ^ (i + 1) :=
            mul_le_mul_of_nonneg_left (hg1' _) hx
        _ = _ := by ring
    have h3 : δ * lam ≤ ((2 : ℝ) / 3) ^ (i + 1) * (δ * L) := by
      rw [hlam]; nlinarith [hpI i hi]
    nlinarith [hp1 (i + 1)]
  have hA : ∀ i ≤ I, β * ((lvA L i : ℝ) + 1) ≤ k (i + 1) := by
    intro i hi
    have ha := lvA_le L i
    have e : ((2 : ℝ) / 3) ^ i * (L / 3) = ((2 : ℝ) / 3) ^ (i + 1) * L / 2 := by
      rw [pow_succ]; ring
    have h1 : β * ((lvA L i : ℝ) + 1) ≤ δ * (((2 : ℝ) / 3) ^ (i + 1) * L) / 2 + 5 := by
      have : (0 : ℝ) ≤ ((2 : ℝ) / 3) ^ (i + 1) * L := by positivity
      nlinarith
    have h2 : δ * lam ≤ δ * (((2 : ℝ) / 3) ^ (i + 1) * L) := by
      rw [hlam]; have := hpI i hi; have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; nlinarith
    have h3 := klo (i + 1)
    have h4 : ((2 : ℝ) / 3) ^ (i + 1) * (δ * L - 1) ≤
        ((2 : ℝ) / 3) ^ (i + 1) * g ^ (i + 1) * (δ * L - 1) := by
      have : 0 ≤ δ * L - 1 := by
        have : lam ≤ L := by rw [hlam]; nlinarith [hp1 (I + 1), (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
        nlinarith
      have hx : 0 ≤ ((2 : ℝ) / 3) ^ (i + 1) * (δ * L - 1) := mul_nonneg (hp _) this
      calc ((2 : ℝ) / 3) ^ (i + 1) * (δ * L - 1) = ((2 : ℝ) / 3) ^ (i + 1) * (δ * L - 1) * 1 := by
            ring
        _ ≤ ((2 : ℝ) / 3) ^ (i + 1) * (δ * L - 1) * g ^ (i + 1) :=
            mul_le_mul_of_nonneg_left (hg1' _) hx
        _ = _ := by ring
    nlinarith [hp1 (i + 1)]
  have hB : ∀ i ≤ I, (k (i + 1) : ℝ) ≤ (2 - β) * lvA L i := by
    intro i hi
    have h1 := kup (i + 1)
    have h2 : δ * g ^ (i + 1) ≤ 1 - β / 2 := (mul_le_mul_of_nonneg_left (hgI i hi) hδ0.le).trans hI2
    have h3 := lvA_ge L i
    have e : ((2 : ℝ) / 3) ^ (i + 1) = 2 / 3 * ((2 : ℝ) / 3) ^ i := by rw [pow_succ]; ring
    have h4 : ((2 : ℝ) / 3) ^ (i + 1) * g ^ (i + 1) * (δ * L) ≤
        ((2 : ℝ) / 3) ^ (i + 1) * (1 - β / 2) * L := by
      have : (0 : ℝ) ≤ ((2 : ℝ) / 3) ^ (i + 1) * L := by positivity
      nlinarith
    have h5 : (2 - β) * (((2 : ℝ) / 3) ^ i * (L / 3)) ≤ (2 - β) * lvA L i :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have e2 : ((2 : ℝ) / 3) ^ (i + 1) * (1 - β / 2) * L = (2 - β) * (((2 : ℝ) / 3) ^ i * (L / 3)) := by
      rw [pow_succ]; ring
    linarith
  -- the conditions of `cond_iter`
  have hk : ∀ i ≤ I, (lvQ L i : ℝ) ^ β ≤ (2 : ℝ) ^ k (i + 1) ∧
      (2 : ℝ) ^ k (i + 1) ≤ (lvQ L i : ℝ) ^ (2 - β) := by
    intro i hi
    constructor
    · calc (lvQ L i : ℝ) ^ β ≤ ((2 : ℝ) ^ (lvA L i + 1)) ^ β :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast lvQ_le L i) hβ.le
        _ = (2 : ℝ) ^ (((lvA L i : ℝ) + 1) * β) := by
            rw [two_rpow_nat, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
        _ ≤ (2 : ℝ) ^ (k (i + 1) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hA i hi])
        _ = (2 : ℝ) ^ k (i + 1) := (two_rpow_nat _).symm
    · calc (2 : ℝ) ^ k (i + 1) = (2 : ℝ) ^ (k (i + 1) : ℝ) := two_rpow_nat _
        _ ≤ (2 : ℝ) ^ ((lvA L i : ℝ) * (2 - β)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hB i hi])
        _ = ((2 : ℝ) ^ lvA L i) ^ (2 - β) := by
            rw [two_rpow_nat, ← Real.rpow_mul (by norm_num)]
        _ ≤ (lvQ L i : ℝ) ^ (2 - β) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast (lvQ_gt L i).le) (by linarith)
  obtain ⟨G, hG1, hG2⟩ := cond_iter (lvQ_prime L) (lvQ_zero L) (lvQ_succ L) β hβ k I hk hP R Z w
    hw hR
  have hw0 : ∀ z, 0 ≤ w z := fun z => (law_nonneg hP Z z).trans (hw z)
  refine ⟨G, fun s u z => ?_, hG2.trans ?_⟩
  · -- the row as a bit string
    haveI : NeZero (lvQ L I) := ⟨(lvQ_prime L I).ne_zero⟩
    have hM : lvQ L I ^ 2 ≤ 2 ^ (2 * (lvA L I + 1)) := by
      calc lvQ L I ^ 2 ≤ (2 ^ (lvA L I + 1)) ^ 2 := Nat.pow_le_pow_left (lvQ_le L I) 2
        _ = 2 ^ (2 * (lvA L I + 1)) := by rw [← pow_mul, mul_comm]
    refine (law_inj_le (fib_nonneg hP _ _)
      (fun v => bitsOf (2 * (lvA L I + 1)) (valPair (lvQ L I) v)) (S := Set.univ)
      (fun _ => trivial)
      (fun v _ v' _ h => valPair_injective (bitsOf_injOn ((valPair_lt v).trans_le hM)
        ((valPair_lt v').trans_le hM) h))
      (fun z => mul_nonneg (by positivity) (hw0 z)) (hG1 s) u z).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (hw0 z)
    -- rate
    have h1 := klo (I + 1)
    have h2 := lvA_le L I
    have e : ((2 : ℝ) / 3) ^ I * (L / 3) = lam / 2 := by rw [hlam, pow_succ]; ring
    have h3 : ((2 : ℝ) / 3) ^ (I + 1) * g ^ (I + 1) ≤ 1 := by
      rw [← hγj]; exact pow_le_one₀ hγ0 (by linarith)
    have h4 : 19 / 20 * lam ≤ ((2 : ℝ) / 3) ^ (I + 1) * g ^ (I + 1) * (δ * L) := by
      rw [hlam]
      have : (0 : ℝ) ≤ ((2 : ℝ) / 3) ^ (I + 1) * L := by positivity
      nlinarith
    have h5 : (0 : ℝ) ≤ ((2 : ℝ) / 3) ^ (I + 1) * g ^ (I + 1) := by
      have := hp (I + 1); have := hg1' (I + 1); positivity
    nlinarith
  · -- the bad mass
    unfold iterErr
    have hW : 0 ≤ ∑ z, w z := sum_nonneg fun z _ => hw0 z
    have hC : (0 : ℝ) ≤ ST_C := by positivity
    have hterm : ∀ i ∈ range (I + 1), (2 : ℝ) ^ i * (ST_C * ((2 : ℝ) ^ k (i + 1)) ^ (3 / 2 - η) *
        (2 : ℝ) ^ (-(k i : ℝ)) * ∑ z, w z) ≤ 2 ^ I * ST_C *
          (2 : ℝ) ^ (-(η / 2 * (δ * lam - 5))) * ∑ z, w z := by
      intro i hi
      have hi' : i ≤ I := by simpa [Nat.lt_succ_iff] using hi
      have hexp : ((2 : ℝ) ^ k (i + 1)) ^ (3 / 2 - η) * (2 : ℝ) ^ (-(k i : ℝ)) ≤
          (2 : ℝ) ^ (-(η / 2 * (δ * lam - 5))) := by
        rw [two_rpow_nat, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h1 := lvK_succ_le hγ0 k0 i
        have h2 : (k (i + 1) : ℝ) * (3 - η) ≤ 2 * k i := by
          calc (k (i + 1) : ℝ) * (3 - η) ≤ γ * k i * (3 - η) := mul_le_mul_of_nonneg_right h1 h3η.le
            _ = 2 * k i := by rw [hγd]; field_simp
        have h3 := klo' i hi'
        nlinarith
      have h2i : (2 : ℝ) ^ i ≤ 2 ^ I := pow_le_pow_right₀ (by norm_num) hi'
      calc (2 : ℝ) ^ i * (ST_C * ((2 : ℝ) ^ k (i + 1)) ^ (3 / 2 - η) * (2 : ℝ) ^ (-(k i : ℝ)) *
            ∑ z, w z) = (2 : ℝ) ^ i * ST_C * (((2 : ℝ) ^ k (i + 1)) ^ (3 / 2 - η) *
              (2 : ℝ) ^ (-(k i : ℝ))) * ∑ z, w z := by ring
        _ ≤ 2 ^ I * ST_C * (2 : ℝ) ^ (-(η / 2 * (δ * lam - 5))) * ∑ z, w z := by
          gcongr
    refine (sum_le_sum hterm).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The number of levels exists: for `0 < δ ≤ 9/10` and `0 < β ≤ 1/20` there is `I` with
`0.95 ≤ δ g^{I+1} ≤ 1 - β/2`. -/
lemma exists_levels {δ β : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 9 / 10) (hβ : 0 < β) (hβ1 : β ≤ 1 / 20) :
    ∃ I : ℕ, 19 / 20 ≤ δ * (3 / (3 - ST_prime_field_eps β)) ^ (I + 1) ∧
      δ * (3 / (3 - ST_prime_field_eps β)) ^ (I + 1) ≤ 1 - β / 2 := by
  classical
  set η := ST_prime_field_eps β
  have hη0 : 0 < η := pos_ST_prime_field_eps β hβ
  have hη1 : η ≤ 1 / 100 := ST_eps_le β
  set g : ℝ := 3 / (3 - η) with hgd
  have h3η : 0 < 3 - η := by linarith
  have hg1 : 1 < g := by rw [hgd, lt_div_iff₀ h3η]; linarith
  have hg2 : g ≤ 39 / 38 := by rw [hgd, div_le_iff₀ h3η]; linarith
  have hex : ∃ n : ℕ, 19 / 20 ≤ δ * g ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((19 / 20) / δ) hg1
    exact ⟨n, by rw [div_lt_iff₀ hδ] at hn; linarith⟩
  set n := Nat.find hex with hnd
  have hn := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h; rw [← hnd, h] at hn; simp at hn; linarith
  obtain ⟨I, hI⟩ : ∃ I, n = I + 1 := Nat.exists_eq_succ_of_ne_zero hn0
  have hmin : ¬ (19 / 20 ≤ δ * g ^ I) := Nat.find_min hex (by omega)
  push_neg at hmin
  refine ⟨I, by rw [← hI]; exact hn, ?_⟩
  rw [pow_succ, ← mul_assoc]
  have : δ * g ^ I * g ≤ 19 / 20 * (39 / 38) :=
    mul_le_mul hmin.le hg2 (by linarith) (by norm_num)
  linarith

end Prob
