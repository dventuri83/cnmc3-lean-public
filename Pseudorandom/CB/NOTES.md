# Correlation breaker with advice

Source: Chattopadhyay's thesis, Ch. 3 (Lemma 3.1.1 look-ahead extractor, Lemma 3.2.1 flip-flop,
Lemma 3.3.1 correlation breaker with advice), in the form used by [Li23, Lemma 5.1]: two
independent sources, `t` tampered copies, constant advice length `ℓ`, constant `t`.
Weights, conditioning and the basic lemmas are those of `Pseudorandom/Prob/`; the
extractors are the (L2) hash `linHash` (`LinExt/Hash.lean`).

| Paper | Lean |
|---|---|
| one round of alternating extraction (fix the seed side, extract, fix the source side) | `round` (`CB/Round.lean`) |
| extractor step with a `δ`-close seed, absolute form | `ext_step` (`CB/Step.lean`) |
| entropy left after fixing a function of one side | `cme_step_same`, `cme_step_other` |
| `X ↔ Z ↔ Y` kept by the fixings | `markov_side`, `markov_step` |
| conditioning on a large subevent (Li23, Lemma 2.24 style) | `exists_cap` (`Prob/Sub.lean`), `condMinEnt_le_weights`, `dev_le_weights` |
| look-ahead extractor | `la0`, `la1` (`CB/FlipFlop.lean`) |
| flip-flop, bit `0` | `hff_false` (2 rounds) |
| flip-flop, bit `1` | `hff_true` (one reweighting, then 4 rounds) |
| both bits | `hff_step` (`CB/ACB.lean`) |
| correlation breaker over the advice bits | `chain`, `chain_inv`, `brokenSet_eq_univ` |
| final strong output `Ext(X, Slice(Q))` | `final_out`, `acb`, `acb_spec` |
| explicit instance | `acbBits`, `acbBits_spec` (`CB/Concrete.lean`) |

## The statement proved (`acbBits_spec`)

Let `A ↔ Z0 ↔ B` (Markov), `H̃∞(xA(A) | Z0) ≥ kx0`, and `yB(B)` be `δ`-close to uniform given
`Z0` (unnormalised: `dev ≤ δ`). Let the copies be `xAi i (A)`, `yBi i (B)` with advice
`zi i ≠ z`. With error parameter `2^{-u}` (`log nX, log nY ≤ u`) and output length `m`:

`dev P (acbBits(xA, yB, z)) (Z0, (acbBits(xAi i, yBi i, zi i))_i, B) ≤ 9^ℓ (4·2^{-u}·mass P + 3δ)`,

provided `kx0` and `nY` exceed the entropy spent along the chain (sums written out in the
statement) and the total error is at most `mass P`. The state length at step `j` is `nqL j`;
it shrinks by a factor about `16(t+1)+4` per half flip-flop, so `nqL 0 = (20+16t)^{2ℓ} O(m+u)`,
which is `O(m + u)` for constant `t` and `ℓ`.

## Differences from the thesis (all deliberate)

1. **Own invariant.** The thesis proofs of Lemmas 3.2.1 and 3.3.1 are sketches. `FFInv` records:
   a conditioning `C` with `A ↔ C ↔ B` and `Z0` a function of `C`; the state `Q` and every copy
   `Qi` are functions of `(B, C)`; the copies in the set `I` ("already broken") are functions of
   `C`; `dev(Q | C) ≤ D`; the min-entropies of `X` and `Y` given `C`. Each half flip-flop keeps the
   invariant, and the copies with a different advice bit join `I` (`brokenSet`). Distinct advice
   gives `I = univ` at the end (`brokenSet_eq_univ`).
2. **Two extractors per look-ahead.** `linHash` outputs at most half its seed, so the second
   look-ahead `la1` uses a second extractor `Ew1` (and `Ey1` on the other side) instead of reusing
   the first one with the same output length.
3. **Final strong output.** The output is `Ext(X, Slice(Q_final))`, which is close to uniform
   given `Z0`, all copy outputs and all of `B`; the thesis states closeness given the copies only.
4. **Shrinking lengths.** Because of 2., the lengths shrink geometrically along the chain
   (`nqR`, `nqL`). This is fine since `ℓ` and `t` are constants in [Li23, Lemma 5.1].
5. **Error recursion.** `D_{j+1} = 3 D_j + 4e·mass`, with `e = ε + 2^{-s0}`; the factor 3 comes
   from the reweighting in the bit-1 half (`exists_cap`). Hence the factor `9^ℓ = 3^{2ℓ}`.

## Use in the proof of (L1)

`markov_with_cond` gives `(A, Z0) ↔ Z0 ↔ (B, Z0)`, so `acbBits_spec` applies with the sides
`A' = (A, Z0)`, `B' = (B, Z0)` when the inputs depend on earlier fixings (as `W_j = Raz(Y, s_j)` in
[Li23]). The application is in `Pseudorandom/Li51/`.
