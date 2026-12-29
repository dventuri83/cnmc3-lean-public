# Theorem 4.3(b): the explicit code without primes (App. C.8)

Case (b) of Theorem 4.3 replaces (L1) = [Li23, Lemma 5.1], whose construction needs a prime of Θ(n)
bits, by (L1♭) = [Li17, Lemma 5.3], which needs none. (L1♭) is a **hypothesis** here (`CB17Fam`),
never an axiom. It is removed in `Pseudorandom/Li17/` for an explicit variant of Li's function, without
GUV: `Prob.L17.cb17Fam : CB17Fam C17 cv17`, and `Paper.theorem_4_3_b_closed`,
`Paper.corollary_C_31_closed` (`Pseudorandom/Li17/PaperFlat.lean`) have no cited hypothesis.

## Files

| File | Paper | Content |
|---|---|---|
| `Cited17.lean` | (L1♭), item X2♭ | `CorrelationBreaker17 C cv`, `CB17Fam C cv` (the objects), `CitedL1flat`, equivalence |
| `Params.lean` | Def. C.29 (lengths) | `flL = ⌈log₂ n⌉` (`Nat.clog 2`), `flσ`, `flE = ⌊σn/L⌋`, `flN1 = E`, `flR = ⌊E/4⌋`, `flD = ⌊E/3⌋`, `flN5`, `flDm`, `flA`, `flEcb = 2^{-E}`; `L² = o(n)` (`ev_flL_sq`), `E → ∞` (`ev_flE_ge`), `E = o(n)` (`ev_flE_le`) |
| `Family.lean` | Thm C.30(i), (ii) for every encoding | `flatExt`, `flatPhi`, `error_arith_flat` (Step 5), `flat_family` (copy of `sharp_family`) |
| `Layout.lean` | Def. C.29 literally, Thm C.30, Cor C.31 | `paperExtFlat`, `paperExtFlat_eq`, `modified_extractor_flat`, `flC = E/(25n)`, `extractor_theorem_flat` |
| `Main.lean` | Thm 4.3(b), Appendix C.6 with `c = c♭(n)` | `explicit_main_flat` (applies the non-asymptotic `explicit_code` with `c = flC C n`) |
| `../../PaperTheoremsFlat.lean` | statements | `Paper.corollary_C_31`, `Paper.theorem_4_3_b` |

Reused unchanged: `extT_nm`, `extT_count` (`ModExt.lean`, `ExtCount.lean`), `explicit_code`
(`Main.lean`), the layout helpers of `PaperLayout.lean`, `hashFam`/`IEFam` for (L2), `Section2.lean`.

## Differences from the paper

* **Readings of (L1♭)**, each making the hypothesis weaker than Li's statement: output length only
  `≥ cv·d` (Li: `⌊d/10⌋`); advice length `a ≥ 2` (for `a = 1` the literal condition reads `d ≥ 0`,
  and the literal statement is then false for small `d`); only `d ≥ d₀`.
* `σ` is written `min(ρ/4, ρ/(4C))`, equal to the paper's `ρ/(4c♭_cb)` since `C > 1`.
* The error of (L2) is `ε_ie = 2^{-β_ie n}` with Lean's `β_ie = shCie = min(15α_ie ρ, μρ/(2C_ie))`
  (the one of case (a)) instead of the paper's `β♭_ie = min(15α_ie ρ, ρ/(20c_ie))`; the proof uses
  only `β_ie n ≥ E` and the length bound, which both choices give.
* `E ≥ 1800` in the paper. Lean asks `E ≥ 2400` and uses only `E ≥ 1800` in Step 5.
* `n₅` counts the bits of `x₅` other than the free coefficient, as in case (a) (`paperN5Flat` is the
  paper's `n₅`).
* `c♭_msg = 1/(3.6·10⁶ c_T)` with `c_T = cTao = 2^1141` (the constant of the proved (T1)).

## What is not formalized

(L1♭) is proved for the variant `cb17` of Li's function in `Pseudorandom/Li17/` (no GUV; the
differences are listed in `Pseudorandom/Li17/NOTES.md`). Li's own function (with GUV) is not
formalized: for it, (L1♭) is the cited result.
