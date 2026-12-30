/-
# The explicit correlation breaker of [Li23, Lemma 5.1] and its parameters

All parameters are functions of the source length `d` and of fixed constants:

* `β44`, `m44`: the constants of Theorem 4.4 (`AdvCB.theorem_4_4`);
* `βc = min β44 (1/20)` and the number of condenser levels `lvI` (`exists_levels`);
* `N = 11·2^{lvI+1}` rows, `tC = 2N` copies in the correlation breaker, advice length `ℓC = lvI + 5`;
* `m0 = d / KC` (block length of the condenser), `bb = lvA m0 lvI` (seed bits of one row),
  `rh = (bb+1)/8`, `uh = (bb+1)/4`, `uu = rh / Ku` (output length), `hh = 3d/20` (prefix of `y`
  used by the inner product).

`liCB d a x y α` is the function of the construction (`NOTES.md`):
`V = IP(x, y₁)`, rows `advSRcond(V, α)`, then `⊕_i acbBits(x, Hash(y, row_i), ⟨i⟩)`.
-/
import Pseudorandom.Li51.Global
import Pseudorandom.Li51.IPBits
import Pseudorandom.Li51.Strong
import Pseudorandom.Li51.Asym
import Pseudorandom.AdvCB.Theorem44
import CnmcLean.Explicit.ExtParams

open Finset Filter Cnmc Cnmc.Explicit AdvCB

namespace Prob

namespace Li51

/-! ### The constants -/

noncomputable def β44 : ℝ := Classical.choose AdvCB.theorem_4_4

lemma β44_pos : 0 < β44 := (Classical.choose_spec AdvCB.theorem_4_4).1

noncomputable def m44 : ℕ := Classical.choose (Classical.choose_spec AdvCB.theorem_4_4).2

lemma thm44 (Pc : PrimeChoice) (m a : ℕ) (hm : m44 ≤ m) (ha : (a : ℝ) ≤ β44 * m) :
    IsNMSCond (advSRcond Pc m a ⌊67 * (β44 * m)⌋₊) (10 * m - β44 * m) ((2 : ℝ) ^ (-(β44 * m)))
      ((2 : ℝ) ^ (-(β44 * m))) :=
  Classical.choose_spec (Classical.choose_spec AdvCB.theorem_4_4).2 Pc m a hm ha

noncomputable def βc : ℝ := min β44 (1 / 20)

lemma βc_pos : 0 < βc := lt_min β44_pos (by norm_num)
lemma βc_le : βc ≤ 1 / 20 := min_le_right _ _
lemma βc_le_β44 : βc ≤ β44 := min_le_left _ _

lemma levels_exist : ∃ I : ℕ, 19 / 20 ≤ βc * (3 / (3 - ST_prime_field_eps βc)) ^ (I + 1) ∧
    βc * (3 / (3 - ST_prime_field_eps βc)) ^ (I + 1) ≤ 1 - βc / 2 :=
  exists_levels βc_pos (βc_le.trans (by norm_num)) βc_pos βc_le

/-- The number of condenser levels. -/
noncomputable def lvI : ℕ := Classical.choose levels_exist

lemma lvI_spec : 19 / 20 ≤ βc * (3 / (3 - ST_prime_field_eps βc)) ^ (lvI + 1) ∧
    βc * (3 / (3 - ST_prime_field_eps βc)) ^ (lvI + 1) ≤ 1 - βc / 2 :=
  Classical.choose_spec levels_exist

/-- The rows: `11` blocks times `2^{lvI+1}` condenser branches. -/
abbrev ιC : Type := Fin 11 × (Fin (lvI + 1) → Bool)

noncomputable def N : ℕ := 11 * 2 ^ (lvI + 1)

lemma card_ιC : Fintype.card ιC = N := by simp [N, Fintype.card_prod, Fintype.card_fun]

noncomputable def tC : ℕ := 2 * N
noncomputable def ℓC : ℕ := lvI + 5
noncomputable def Kq : ℕ := 6 * (150 * (1 + tC)) ^ (2 * ℓC)
noncomputable def Ku : ℕ := 48 * ℓC * (1 + tC) * Kq + 6
noncomputable def KC : ℕ := 1000 * N

lemma N_pos : 0 < N := by unfold N; positivity
lemma KC_pos : 0 < KC := by unfold KC; have := N_pos; omega
lemma Ku_pos : 0 < Ku := by unfold Ku; omega
lemma Kq_pos : 0 < Kq := by unfold Kq; positivity

lemma card_ιC_le : Fintype.card ιC ≤ Fintype.card (Fin ℓC → Bool) := by
  rw [card_ιC]; simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, N]
  have : 2 ^ ℓC = 2 ^ (lvI + 1) * 16 := by
    rw [show ℓC = (lvI + 1) + 4 by simp [ℓC], pow_add]; norm_num
  rw [this]; omega

/-- The advice `⟨i⟩` of row `i`: any fixed injection of the rows into `ℓC` bits. -/
noncomputable def advE : ιC → Fin ℓC → Bool :=
  (Classical.choice (Function.Embedding.nonempty_of_card_le card_ιC_le) : ιC ↪ (Fin ℓC → Bool))

lemma advE_injective : Function.Injective advE :=
  (Classical.choice (Function.Embedding.nonempty_of_card_le card_ιC_le)).injective

/-! ### The parameters as functions of `d` -/

noncomputable def m0 (d : ℕ) : ℕ := d / KC
noncomputable def bb (d : ℕ) : ℕ := lvA (m0 d) lvI
noncomputable def rh (d : ℕ) : ℕ := (bb d + 1) / 8
noncomputable def uh (d : ℕ) : ℕ := (bb d + 1) / 4
noncomputable def uu (d : ℕ) : ℕ := rh d / Ku
def hh (d : ℕ) : ℕ := 3 * d / 20
noncomputable def μ (d : ℕ) : ℕ := ⌊67 * (β44 * m0 d)⌋₊

/-- The primes of the construction: one choice for the extractor of Theorem 4.4 (`cz`), one for
the inner product (`ip`) and one for the levels of the somewhere condenser (`cond`). -/
structure LiPrimes where
  cz : PrimeChoice
  ip : PrimeChoice
  cond : PrimeChoice

/-- The least prime in every window, for the three uses. -/
noncomputable def LiPrimes.least : LiPrimes := ⟨PrimeChoice.least, PrimeChoice.least, PrimeChoice.least⟩

/-- **The explicit correlation breaker**, for the primes `Q`. -/
noncomputable def liCBP (Q : LiPrimes) (d a : ℕ) (x y : AdvCB.Bits d) (α : AdvCB.Bits a) :
    AdvCB.Bits (uu d) :=
  cbOut tC ℓC (uu d) (uu d) d (bb d) (rh d) advE x y
    (rowsOf Q.cond (m0 d) lvI (advSRcond Q.cz (m0 d) a (μ d)
      (ipOut Q.ip (hh d) (m0 d) x (prefixBits y : AdvCB.Bits (2 * hh d))) α))

/-- **The explicit correlation breaker**, with the least prime in every window. -/
noncomputable def liCB (d a : ℕ) (x y : AdvCB.Bits d) (α : AdvCB.Bits a) : AdvCB.Bits (uu d) :=
  liCBP LiPrimes.least d a x y α

/-! ### The length of the state of the correlation breaker -/

lemma nqR_le (t u m k : ℕ) : nqR t u m k ≤ (150 * (1 + t)) ^ k * (6 * (m + u + 1)) := by
  induction k with
  | zero => simp only [nqR, pow_zero, one_mul]; omega
  | succ k ih =>
    have hc : 1 ≤ (150 * (1 + t)) ^ k := Nat.one_le_pow _ _ (by omega)
    set c := (150 * (1 + t)) ^ k
    set W := m + u + 1
    have hX := ih
    have h1 : nqR t u m (k + 1) ≤ (1 + t) * (20 * nqR t u m k + 111 * (u + 1)) := by
      simp only [nqR]
      set X := nqR t u m k
      have : 4 * X + 21 * u + 8 ≤ (1 + t) * (4 * X + 21 * u + 8) := Nat.le_mul_of_pos_left _ (by omega)
      calc (1 + t) * (16 * X + 90 * u + 30) + 4 * X + 21 * u + 8
          ≤ (1 + t) * (16 * X + 90 * u + 30) + (1 + t) * (4 * X + 21 * u + 8) := by omega
        _ = (1 + t) * (20 * X + 111 * u + 38) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have h2 : 111 * (u + 1) ≤ 111 * (c * W) := by
      apply Nat.mul_le_mul_left
      calc u + 1 ≤ W := by omega
        _ ≤ c * W := Nat.le_mul_of_pos_left _ hc
    calc nqR t u m (k + 1) ≤ (1 + t) * (20 * (c * (6 * W)) + 111 * (c * W)) := by
          refine h1.trans (Nat.mul_le_mul_left _ ?_); omega
      _ ≤ (150 * (1 + t)) ^ (k + 1) * (6 * W) := by
          rw [pow_succ]
          have e1 : (1 + t) * (20 * (c * (6 * W)) + 111 * (c * W)) = 231 * ((1 + t) * (c * W)) := by
            ring
          have e2 : c * (150 * (1 + t)) * (6 * W) = 900 * ((1 + t) * (c * W)) := by ring
          rw [e1, e2]; omega

lemma nq0_le (t ℓ u : ℕ) (hu : 1 ≤ u) :
    nqL t ℓ u u 0 ≤ 3 * (6 * (150 * (1 + t)) ^ (2 * ℓ)) * u := by
  unfold nqL; simp only [Nat.sub_zero]
  refine (nqR_le t u u (2 * ℓ)).trans ?_
  nlinarith [Nat.one_le_pow (2 * ℓ) (150 * (1 + t)) (by omega)]

end Li51

end Prob
