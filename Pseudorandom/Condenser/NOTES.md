# Somewhere condenser

[Li23, Thm. 2.22] (rate `δ → 1 - β` somewhere condenser with `D = O(1)` rows, cited from
[BKSSW05], [Raz05], [Zuckerman07]) is proved here for the condenser of [Zuckerman07, Sec. 8.1],
iterated a constant number of times, in conditional form and with unnormalised weights.
The incidence theorem over `𝔽_p` is `ST_prime_field` (ported from lean-bourgain).

| Paper | Lean |
|---|---|
| [Zuckerman07, Thm. 8.2] incidence theorem over `𝔽_p` | `ST_prime_field` (`Incidence/Incidence.lean`) |
| [Zuckerman07, Thm. 8.3] one-bit condenser `(a,b,c) ↦ ((b, ab+c), (a,c))` | `cond_step` (`Condenser/Step.lean`) |
| iteration ([Zuckerman07, Thm. 3.2], [BKSSW05]) | `cond_iter` (`Condenser/Iter.lean`) |
| explicit primes, lengths, entropies | `nextPrime`, `lvA`, `lvQ`, `lvK`, `condRow` (`Condenser/Schedule.lean`) |
| [Li23, Thm. 2.22] with target rate `0.9` | `cond_rate`, `exists_levels` |

## Statement (`cond_rate`)

Let `η = ST_prime_field_eps β` (the incidence exponent), `g = 3/(3-η)`, and `I` with
`0.95 ≤ δ g^{I+1} ≤ 1 - β/2` (`exists_levels` gives one for `0 < δ ≤ 0.9`, `0 < β ≤ 1/20`).
Let `R : Ω → Bits L` have probability at most `2^{-⌊δL⌋} w(z)` in each fibre `Z = z`, where `w`
bounds the fibre masses. If `λ = (2/3)^{I+1} L ≥ 280` and `δλ ≥ 20`, there is a selector
`G(R, Z) ∈ Option (Fin (I+1) → Bool)` such that the row `condRow L I s R` of the selected branch `s`
has probability at most `2^{-0.9 M} w(z)` in each fibre (`M = 2(lvA L I + 1) = Θ(L)` is the row
length), and `G = none` has mass at most `(I+1) 2^I C 2^{-(η/2)(δλ - 5)} Σ_z w(z)`.

## Differences from the papers

1. **Conditional form.** The papers state the condenser for a single source; here the source has
   min-entropy given `Z`, and everything is done in each fibre with a reference `w(z)` (a bound on
   the fibre mass and on the conditional probabilities). This is what [Li23, Lemma 5.1] uses
   ("conditioned on the fixing of `R'_1`, `R_1` has min-entropy ...").
2. **Selector instead of convex combinations.** "`ε`-close to a convex combination of elementary
   somewhere sources" becomes a selector `G` that is a function of `(R, Z)`: the branch whose row is
   light, or `none` (mass `≤ ε`). [Zuckerman07, Lemmas 8.5, 8.6] are not needed.
3. **Prime fields of decreasing size.** Each level uses the smallest prime above `2^{a_i}`
   (Bertrand gives `≤ 2^{a_i+1}`), and the output pair in `𝔽_{q_i}^2` is encoded injectively into
   `𝔽_{q_{i+1}}^3`. [Zuckerman07] uses `𝔽_{2^p}`; [Li23] cites the condenser without details.
4. **Constants.** The rate grows by the factor `g = 3/(3-η)` per level, with the incidence exponent
   `η` of lean-bourgain (very small), so the number of levels `I + 1` and the number of rows
   `2^{I+1}` are huge constants. They are constants, as in [Li23, Thm. 2.22].
