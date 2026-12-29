# Sum-product over F_p^4 (Chattopadhyay 2016, Theorem 11.2.10)

Notation: for B ⊆ R (a commutative ring), `SP B k = k • (B^k ∪ -B^k ∪ {0})`
(signed sums of k-fold products). It contains Bourgain's unsigned `k B^k`.

| File | Content | Source |
|---|---|---|
| Covering.lean | `card_add_mul_card_inter_mul_card_inter_le` | Bourgain 2005, Lemma 5 |
| KatzTao.lean | `katz_tao` (explicit constant `ktBound`) | Bourgain 2005, Lemma 4 = thesis Lemma 11.2.27 |
| Signed.lean | `SPg`, `SP` and their algebra | |
| Fp.lean | `SP_eq_univ` (from `GUS` of lean-bourgain) | replaces Bourgain 2005, Lemma 1 |
| Fp2.lean | `SP_Fp2_eq_univ` | thesis Lemma 11.2.28 = Bourgain 2005, Lemma 2 |
| Fp4.lean | `lemma_11_2_26`, `theorem_11_2_10` | thesis Lemma 11.2.26, Theorem 11.2.10 |

Differences from the thesis:
- Signed sums. With them, case 1 of Lemma 11.2.26 gives `|SP B k| ≥ p^3` directly, so the
  conclusion has `p^3` where the thesis has `p^(7/3)` (no Plünnecke step needed there).
- Repairs: in case 2 of Lemma 11.2.26 the thesis compares `k₀B^{k₀} + k₀B^{k₀}` with `kB^k`,
  which the hypothesis does not cover; we multiply by a power of a unit of `B`. The counting
  in Claim 11.2.30 is redone (at most two solutions of a quadratic with nonzero leading
  coefficient). With signed sums `z = 0` in Claim 11.2.30 is automatic.
- Theorem 11.2.10 is stated with explicit parameters (`N`, `J`, `K`) for sets of units; the
  thesis's asymptotic wording (`p^τ`, `|A ∩ (F_p^*)^4| ≥ |A|/2`) would be a corollary, which is not formalized.
