/-
# Theorem 5.2 (random 3-state code) and its existential corollary

`m = 2^n`, `Σ = {0,1}^n`, `ℳ = {0,1}^{n/128}`, `p = m^{-9/8}`. `main3` is Theorem 5.2: with
probability at least `1 - 2m^{-1/64}`, every `Γ_μ` is nonempty and the code is `ε`-continuously
non-malleable against the super-strong oracle, `ε(q) = min{1, 2m^{-5/384} + 6q m^{-3/128}}`.
The good events do not depend on `q`, so one draw works for every `q`.
-/
import CnmcLean.ThreeState.GoodProb
import CnmcLean.ThreeState.Secure

namespace Cnmc

namespace ThreeState

section CNM

open Finset

variable {Q M : Type} [Fintype Q] [DecidableEq Q] [Fintype M] [DecidableEq M]

/-- The event of Theorem 5.2: every `Γ_μ` is nonempty and the code is `ε`-continuously
non-malleable against the super-strong oracle (Definition 2.3(ii)). -/
def CNMCode (ε : ℕ → ℝ) (Pres : Finset (Word 3 Q)) (lab : Word 3 Q → M) : Prop :=
  ∃ h : ∀ m, ((codeOf Pres lab).cls m).Nonempty,
    ((codeOf Pres lab).code h).IsCNM .superStrong ε

set_option maxRecDepth 10000 in
/-- Theorem 5.2. -/
theorem main3 (n : ℕ) (hn : 128 ∣ n) (hn' : 1536 ≤ n) :
    1 - 2 * ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 64 : ℝ)) ≤
      prob (Q := Fin n → Bool) (M := Fin (n / 128) → Bool)
        (((2 ^ n : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)))
        (CNMCode (fun q => min 1 (2 * ((2 ^ n : ℕ) : ℝ) ^ (-(5 / 384 : ℝ)) +
          6 * (q : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ (-(3 / 128 : ℝ))))) := by
  obtain ⟨k, rfl⟩ := hn
  have hk : 12 ≤ k := by omega
  rw [Nat.mul_div_cancel_left k (by norm_num)]
  set x : ℝ := (2 : ℝ) ^ k with hxdef
  have hx : 4096 ≤ x := by
    calc (4096 : ℝ) = 2 ^ 12 := by norm_num
      _ ≤ x := pow_le_pow_right₀ (by norm_num) hk
  have hx0 : 0 < x := by linarith
  have hNx : ((2 ^ (128 * k) : ℕ) : ℝ) = x ^ 128 := by
    push_cast; rw [hxdef, ← pow_mul, mul_comm]
  have hpow : ∀ r : ℝ, ((2 ^ (128 * k) : ℕ) : ℝ) ^ r = x ^ (128 * r) := by
    intro r
    rw [hNx, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hp : ((2 ^ (128 * k) : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) = (x ^ 144)⁻¹ := by
    rw [hpow, show (128 : ℝ) * -(9 / 8) = -((144 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hfail : ((2 ^ (128 * k) : ℕ) : ℝ) ^ (-(1 / 64 : ℝ)) = (x ^ 2)⁻¹ := by
    rw [hpow, show (128 : ℝ) * -(1 / 64) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  set y : ℝ := x ^ (-(1 / 3 : ℝ)) with hydef
  have hy : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hxy : x * y ^ 3 = 1 := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num [Real.rpow_neg_one]
  have hy1 : y ≤ 1 / 16 := by
    by_contra hlt
    push Not at hlt
    have h1 : (1 / 16 : ℝ) ^ 3 < y ^ 3 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    have h2 : 0 < y ^ 3 := by positivity
    nlinarith
  have herr : ((2 ^ (128 * k) : ℕ) : ℝ) ^ (-(5 / 384 : ℝ)) = y ^ 5 := by
    rw [hpow, hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have herr9 : ((2 ^ (128 * k) : ℕ) : ℝ) ^ (-(3 / 128 : ℝ)) = y ^ 9 := by
    rw [hpow, hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  rw [hp, hfail, herr, herr9]
  set l : ℝ := Real.log (x ^ 128) with hldef
  have hexp : Real.exp l = x ^ 128 := Real.exp_log (by positivity)
  have hlk : l = 128 * (k * Real.log 2) := by
    rw [hldef, Real.log_pow, hxdef, Real.log_pow]; norm_num
  have hlog1 : 0.6 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hkr : (12 : ℝ) ≤ k := by exact_mod_cast hk
  have hkx : (k : ℝ) ≤ x := by
    rw [hxdef]; exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hl1 : 1 ≤ l := by rw [hlk]; nlinarith
  have hl : 6 * l ≤ x ^ 2 := by rw [hlk]; nlinarith
  have hQ : (Fintype.card (Fin (128 * k) → Bool) : ℝ) = x ^ 128 := by
    rw [← hNx]; simp
  have hM : (Fintype.card (Fin k → Bool) : ℝ) = x := by
    simp [hxdef]
  have hbad := prob_not_good (Q := Fin (128 * k) → Bool) (M := Fin k → Bool)
    hx hl hl1 hexp hQ hM
  have hsum := prob_not (Q := Fin (128 * k) → Bool) (M := Fin k → Bool) (x ^ 144)⁻¹
    (Good x l)
  rw [prob_true (p_nonneg hx) (p_le_one hx)] at hsum
  -- the good events do not depend on `q`: one draw works for every `q`
  have hmono := prob_mono (Q := Fin (128 * k) → Bool) (M := Fin k → Bool) (p_nonneg hx)
    (p_le_one hx) (P := Good x l)
    (P' := CNMCode (fun q => min 1 (2 * y ^ 5 + 6 * (q : ℝ) * y ^ 9))) fun Pres lab G => by
      obtain ⟨h, hs⟩ := secure_of_good hx (by linarith) hQ hM G hl hy hy1 hxy
      exact ⟨h, fun q μ₀ μ₁ hμ A => le_min (Paper.Code.advantage_le_one _ _ _ _ _) (hs q μ₀ μ₁ hμ A)⟩
  linarith

end CNM

/-- Existential form of Theorem 5.2: for every admissible `n` there is a 3-state code with
`2^{n/128}` messages over `({0,1}^n)^3` that is `ε`-continuously non-malleable with
`ε(q) = min{1, 2m^{-5/384} + 6q m^{-3/128}}`, `m = 2^n`. -/
theorem exists_code_cnm (n : ℕ) (hn : 128 ∣ n) (hn' : 1536 ≤ n) :
    ∃ C : Paper.Code (fun _ : Fin 3 => Fin n → Bool) (Fin (n / 128) → Bool),
      C.IsCNM .superStrong (fun q => min 1 (2 * ((2 ^ n : ℕ) : ℝ) ^ (-(5 / 384 : ℝ)) +
          6 * (q : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ (-(3 / 128 : ℝ)))) := by
  classical
  have hmain := main3 n hn hn'
  have hN : (2 : ℝ) ^ 128 ≤ ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : 0 < 1 - 2 * ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 64 : ℝ)) := by
    have h1 : ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 64 : ℝ)) ≤ ((2 : ℝ) ^ 128) ^ (-(1 / 64 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hN (by norm_num)
    have h2 : ((2 : ℝ) ^ 128) ^ (-(1 / 64 : ℝ)) = 1 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    linarith
  by_contra hno
  push_neg at hno
  have hzero : prob (Q := Fin n → Bool) (M := Fin (n / 128) → Bool)
      (((2 ^ n : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)))
      (CNMCode (fun q => min 1 (2 * ((2 ^ n : ℕ) : ℝ) ^ (-(5 / 384 : ℝ)) +
          6 * (q : ℝ) * ((2 ^ n : ℕ) : ℝ) ^ (-(3 / 128 : ℝ))))) = 0 := by
    unfold prob
    refine Finset.sum_eq_zero fun Pres _ => Finset.sum_eq_zero fun lab _ => ?_
    rw [if_neg]
    rintro ⟨h, hsec⟩
    exact hno _ hsec
  linarith

end ThreeState

end Cnmc
