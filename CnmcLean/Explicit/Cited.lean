/-
# The two cited building blocks of the extractor (Appendix C.7.1)

* `IsStrongCB`, `CorrelationBreaker`: (L1) = [Li23, Definition 3.3 and Lemma 5.1];
* `IsSeededExt`, `SeededExtractor`: (L2) = [Li17, Theorem 7.5] = [Li23, Theorem 2.16].

They are hypotheses of the final theorem, never axioms.
-/
import CnmcLean.Explicit.Extractor

open Finset

namespace Cnmc

namespace Explicit

section Defs

variable {B A V R O : Type*} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]
  [Fintype R] [Fintype O] [DecidableEq O]

/-- [Li23, Def. 3.3], strong version: `cb` is a strong `(k, k, ε)`-correlation breaker with advice.
`PX` is the joint law of `(X, X')` and `PY` the joint law of `(Y, Y')`; the two pairs are
independent, only `X` and `Y` need min-entropy, and the displayed sum is
`SD((cb(X,Y,α), cb(X',Y',α'), Y, Y') ; (U, cb(X',Y',α'), Y, Y'))`. -/
def IsStrongCB (cb : B → B → A → V) (k ε : ℝ) : Prop :=
  ∀ PX PY : FinDist (B × B),
    (∀ b, ∑ b', PX.prob (b, b') ≤ (2 : ℝ) ^ (-k)) → (∀ b, ∑ b', PY.prob (b, b') ≤ (2 : ℝ) ^ (-k)) →
    ∀ α α' : A, α ≠ α' →
      (1 / 2) * ∑ y : B × B, ∑ v, ∑ v',
        |(∑ x : B × B, if cb x.1 y.1 α = v ∧ cb x.2 y.2 α' = v' then PX.prob x * PY.prob y else 0) -
          1 / (Fintype.card V : ℝ) *
            ∑ x : B × B, if cb x.2 y.2 α' = v' then PX.prob x * PY.prob y else 0| ≤ ε

/-- `E` is a strong seeded `(k, ε)`-extractor: the displayed sum is `SD((E(X,R),R) ; (U,R))`, with
`R` a uniform seed. -/
def IsSeededExt (E : B → R → O) (k ε : ℝ) : Prop :=
  ∀ X : FinDist B, HasMinEntropy X k →
    (1 / 2) * ∑ r : R, ∑ o : O,
      |(∑ x, if E x r = o then X.prob x * (1 / (Fintype.card R : ℝ)) else 0) -
        1 / (Fintype.card O : ℝ) * (1 / (Fintype.card R : ℝ))| ≤ ε

/-- (L1) = [Li23, Lemma 5.1], with the constants `C` and `cv` (output length at least `cv·d` for
all large `d`). Logarithms are in base 2. The source also says that `cb` is explicit. -/
def CorrelationBreaker (C cv : ℝ) : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ (a : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
    C * (a + Real.logb 2 (1 / ε)) ≤ d →
    ∃ (m : ℕ) (cb : (Fin d → Bool) → (Fin d → Bool) → (Fin a → Bool) → (Fin m → Bool)),
      cv * d ≤ m ∧ IsStrongCB cb (0.9 * d) ε

/-- (L2) = [Li17, Theorem 7.5], with the constants `αie` and `Cie` (seed length at most
`Cie·log(n/ε)`), for all large `n`. The output length `0.3d` is written `⌊3d/10⌋` and is positive.
The source also says that `IExt(·, r)` is linear, which only matters for the running time. -/
def SeededExtractor (αie Cie : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, (2 : ℝ) ^ (-(αie * n)) < ε → ε < 1 →
    ∃ (d : ℕ) (E : (Fin n → Bool) → (Fin d → Bool) → (Fin (3 * d / 10) → Bool)),
      (d : ℝ) ≤ Cie * Real.logb 2 (n / ε) ∧ 1 ≤ 3 * d / 10 ∧ IsSeededExt E (0.9 * n) ε ∧
      ∀ r o, (univ.filter fun x => E x r = o).card * 2 ^ (3 * d / 10) = 2 ^ n

end Defs

section Deviation

/-- `Σ_v |1[a = v] - 1/|V|| ≤ 2`. -/
lemma sum_abs_dev {V : Type*} [Fintype V] [DecidableEq V] (a : V) :
    ∑ v, |(if a = v then (1 : ℝ) else 0) - 1 / (Fintype.card V : ℝ)| ≤ 2 := by
  haveI : Nonempty V := ⟨a⟩
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  calc _ ≤ ∑ v, ((if a = v then (1 : ℝ) else 0) + 1 / (Fintype.card V : ℝ)) := by
        refine Finset.sum_le_sum fun v _ => (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by split_ifs <;> norm_num : (0 : ℝ) ≤ if a = v then (1 : ℝ) else 0),
          abs_of_nonneg (by positivity)]
    _ = 2 := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ]
        field_simp; norm_num

/-- `1[a' = v'] (1[a = v] - 1/|V|)`: its expectation is `Pr[A = v, A' = v'] - Pr[U = v, A' = v']`. -/
noncomputable def devTerm {V : Type*} [Fintype V] [DecidableEq V] (a a' v v' : V) : ℝ :=
  if a' = v' then (if a = v then (1 : ℝ) else 0) - 1 / (Fintype.card V : ℝ) else 0

lemma sum_abs_devTerm {V : Type*} [Fintype V] [DecidableEq V] (a a' : V) :
    ∑ v, ∑ v', |devTerm a a' v v'| ≤ 2 := by
  refine le_trans (le_of_eq ?_) (sum_abs_dev a)
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single a']
  · simp [devTerm]
  · intro b _ hb; simp [devTerm, Ne.symm hb]
  · simp

end Deviation

end Explicit

end Cnmc
