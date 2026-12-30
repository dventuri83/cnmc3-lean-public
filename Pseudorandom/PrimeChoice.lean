/-
# A choice of primes in the windows `(2^a, 2^{a+1}]`

The variant of Li's correlation breaker (`Pseudorandom/Li51/`) works in prime fields `𝔽_p` with
`2^a < p ≤ 2^{a+1}` for some lengths `a`: in the extractor of Theorem 4.4 (`AdvCB.advSRcondP`), in
the levels of the somewhere condenser (`Prob.condRow`) and in the inner product (`Prob.Li51.ipOut`).
A `PrimeChoice` is one prime in every window; the proofs use only that `p a` is a prime in the window
of `a`. `PrimeChoice.least` takes the least prime in every window (Bertrand's postulate).
-/
import Mathlib

namespace Prob

/-- One prime `p a` in every window `(2^a, 2^{a+1}]`. -/
structure PrimeChoice where
  p : ℕ → ℕ
  prime : ∀ a, (p a).Prime
  gt : ∀ a, 2 ^ a < p a
  le : ∀ a, p a ≤ 2 ^ (a + 1)

namespace PrimeChoice

lemma pos (P : PrimeChoice) (a : ℕ) : 0 < P.p a := (P.prime a).pos

/-- `p a` as a positive natural number. -/
def pnat (P : PrimeChoice) (a : ℕ) : ℕ+ := ⟨P.p a, P.pos a⟩

instance fact_prime (P : PrimeChoice) (a : ℕ) : Fact (P.pnat a : ℕ).Prime := ⟨P.prime a⟩

lemma exists_prime_window (a : ℕ) : ∃ p, 2 ^ a < p ∧ p.Prime := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (2 ^ a + 1)
  exact ⟨p, hp1, hp2⟩

open Classical in
/-- The least prime above `2^a`. -/
noncomputable def leastP (a : ℕ) : ℕ := Nat.find (exists_prime_window a)

lemma leastP_spec (a : ℕ) : 2 ^ a < leastP a ∧ (leastP a).Prime := by
  classical exact Nat.find_spec (exists_prime_window a)

lemma leastP_le (a : ℕ) : leastP a ≤ 2 ^ (a + 1) := by
  classical
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ a) (by positivity)
  exact (Nat.find_min' (exists_prime_window a) ⟨h1, hp⟩).trans (by rw [pow_succ]; linarith)

/-- The least prime in every window. -/
noncomputable def least : PrimeChoice :=
  ⟨leastP, fun a => (leastP_spec a).2, fun a => (leastP_spec a).1, leastP_le⟩

end PrimeChoice

end Prob
