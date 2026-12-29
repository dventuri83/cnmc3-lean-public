# Probability toolkit for [Li23, Lemma 5.1]

Random variables are functions on a finite type `Ω` with nonnegative weights `P` that need not sum
to one. Conditioning on `Z = z` is the restriction `fib P Z z`, and every "fix `Z`" step of the
papers becomes a sum over the fibres of `Z` (`dev_pair`, `dev_eq_sum_sdU`).

| Paper | Lean |
|---|---|
| `(R ≈_ε U) \| Z` [CL22] | `dev P R Z ≤ ε * mass P` |
| `H∞(X) ≥ k` | `MinEnt P X k` |
| `H̃∞(X \| Z) ≥ k` [Li23, Def. 2.9] | `CondMinEnt P X Z k` |
| [Li23, Lemma 2.10] | `mass_bad_le` |
| [Li23, Lemma 2.11] | `condMinEnt_pair` |
| [Li23, Lemma 2.24] | `mass_bad_fix` |
| `X ↔ Z ↔ Y` [CL22, Def. 3.24] | `Markov P X Z Y` |
| [CL22, Lemma 3.25] | `markov_fn_left/right`, `markov_fix_left/right` |
| strong seeded extractor [Li23, Def. 2.7] | `IsSExt` |
| extractor with a `δ`-close seed, error `ε + δ` | `dev_ext` |
| [CL22, Lemma 3.26] independence merging | `indep_merge` |
| `R = R_A + R_B` with `R_B` fixed | `dev_shift` |

Differences from the papers: `indep_merge` is stated for abstract variables (source side `A`,
seed side `B`, outputs on the tampered copies `W_S = hS(A, Y_S)`, `W_T = hT(X_T, B)`), and the
entropy loss `tm` of [CL22] is `ℓ` with `|range W_S| ≤ 2^ℓ`; the error is `ε + 2^{-s} + δ`, which is
the paper's `2ε + δ` for `s = log(1/ε)`.

## Linear seeded extractors (`Pseudorandom/LinExt/Hash.lean`)

`linHash n b r : Bits n → Bits (2(b+1)) → Bits r` is the (L2) hash of `CnmcLean.Explicit.SeededExt`
with a fixed choice of the field `𝔽_{2^{b+1}}`. Proved: strong seeded extractor (`linHash_spec`,
`linHash_spec_log`: `k ≥ r + 2 log(1/ε)` and `b + 1 ≥ r + log n + 2 log(1/ε)`), linear over `𝔽₂`
for each seed (`linHash_xor`), equal fibres. It replaces both [CL22, Lemma 3.12] and
[CL22, Lemma 3.13]. Difference: the output is at most half the seed, so every round of
alternating extraction shortens the strings by a constant factor. In [Li23, Lemma 5.1] the advice
length and the number of tampered copies are constants, so the number of rounds is a constant and
the starting length is still `O(log(n/ε))`, with a larger constant.

## Inner product and weak seeds (`Pseudorandom/LinExt/IP.lean`, `WeakSeed.lean`)

* `ip_dev_prob` = [Li23, Thm. 2.20]: `IP(X, Y)` over `𝔽_n²` (`n` prime), reduced mod `m`, for
  independent `X, Y` of min-entropies `k₁, k₂`, is close to uniform given `Y`, with error
  `½ (m (6 ln n + 6) n 2^{-(k₁+k₂)/2} + m/n)`. General (not flat) sources: Cauchy-Schwarz with
  weights `Pr[Y = y]` and Parseval. Difference: field `𝔽_n` with `n` prime and output mod `m`
  instead of `𝔽_{2^m}`; the same rates up to constants.
* `dev_ext_weak`: a strong seeded `(k, ε)`-extractor with a seed of min-entropy `log|σ| - Δ` has
  error `2^Δ ε`. With the (L2) hash (`linHash`, error `ε` for seed length `2(b+1)` and
  `2 log(1/ε) ≤ b + 1 - r - log n`) and a seed of rate `0.9` (from the somewhere condenser,
  `Condenser/Schedule.lean`), `Δ = 0.2(b+1)` and the error is `2^{-Ω(b)}`. This replaces Raz's
  extractor [Li23, Thm. 2.21], whose proof is not formalised.
