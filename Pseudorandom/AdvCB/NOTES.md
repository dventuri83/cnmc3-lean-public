# The non-malleable somewhere condenser of [Li23, Section 4]

## Files

| File | Content | Source |
|---|---|---|
| `Defs.lean` | `IsNMSCond` = [Li23, Def. 4.1] in measure form; `isNMSCond_sd` (it implies the form of [Li23]); mixtures; `isNMSCond_of_flat` (reduction to flat sources and deterministic tampering); `condGood_of_parts` | Li23 §4 |
| `Lemma226.lean` | `piece_lemma` = [Li23, Lemma 2.26], count form | Li23 §2 |
| `Parts.lean` | count bound tools; `light_part` (use of Lemma 2.24 for the rows `i ≤ ℓ`); `exists_blockwise` (averaging step of Claim 4.3) | Li23 §4 |
| `Lemma42.lean` | `heavy_part` (Claim 4.3 + Lemma 2.26), `lemma42_flat`, `lemma42` = [Li23, Lemma 4.2] with explicit parameters | Li23 §4 |
| `Theorem44.lean` | `extHyp_E10` (thesis Thm 11.2.20 gives the hypothesis of Lemma 4.2), `arith44`, `advSRcond`, `theorem_4_4` = [Li23, Thm 4.4] | Li23 §4 |

## Differences from [Li23]

1. **Definition 4.1** is stated with measures: the law of `(cond(X,α), cond(X',α'))` is bounded below
   pointwise by `Σ_j μ_j`, of total mass `≥ 1 - ε`, where `μ_j` satisfies
   `μ_j(z_j = u, z'_j = u') ≤ θ μ_j(z'_j = u')`, `θ = 2^{-k'}`. `isNMSCond_sd` shows that this implies
   the definition of [Li23] with the same `ε`.
2. **Proof of Lemma 4.2.** Because the measures are not normalised, the two cases of [Li23] are
   handled together, and the set `B` of small `T_i` is not needed. Lemma 2.26 is proved by removing
   the heavy cells (constant 8 instead of a move to a nearby distribution). The greedy loop of
   Claim 4.3 stops when fewer than `r` points are left, and uses the projections of the current set;
   the averaging counts the functions in a product of sets instead of choosing them at random.
3. **The extractor.** [Li23, Thm 4.4] uses the 10-source extractor of Chattopadhyay–Zuckerman. We use
   thesis Theorem 11.2.20 (8 sources in `F_p`, one in `F_p²`, `NMExt/`): blocks 9 and 10 form the
   source in `F_p²`. Each block of `m` bits with the advice appended is encoded into `F_p`, `p` the
   least prime in `(2^{m+a}, 2^{m+a+1}]`. The advice makes the first tampering function
   fixed-point-free.
4. **Parameters of Theorem 4.4.** Input `10m` bits, 11 rows of `m` bits, advice `a ≤ βm`, output of
   the extractor `⌊67βm⌋` bits (padded), `k = 10m - βm`, `k' = βm`, error `2^{-βm}`. Here
   `β = min(δ, 1)/140` with `δ` from Theorem 11.2.20, so `β` is a constant that exists (the proof
   chooses it), as in [Li23].

## Where the other parts of (L1) are

| Part of the proof of [Li23, Lemma 5.1] | Lean |
|---|---|
| fixing a variable lowers the min-entropy by its length (Lemma 2.24) | `mass_bad_fix` (`Prob/`), `wme_fix` (`Li51/Wme.lean`) |
| the inner-product extractor (Theorem 2.20) | `LinExt/IP.lean`, `Li51/IPBits.lean` |
| the somewhere condenser (Theorem 2.22) | `Condenser/` |
| Raz's extractor (Theorem 2.21) | replaced by the hash of (L2) with a weak seed: `LinExt/WeakSeed.lean` |
| the affine correlation breaker (Theorem 3.7) | replaced by the breaker `acbBits` for independent sources: `CB/` |
| the assembly, and the family `liFam` | `Li51/` |
