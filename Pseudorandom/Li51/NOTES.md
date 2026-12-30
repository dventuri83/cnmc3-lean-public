# (L1) = [Li23, Lemma 5.1] for an explicit variant of Li's function

An explicit function `liCB d a` (defined in Lean) with `IsStrongCB (liCB d a) (0.9 d) ε` for
`d ≥ C (a + log(1/ε))`, packaged as `liFam : CBFam liC liCv`. It gives Theorems 2.8 and 4.3(a) without
the hypothesis (L1) (`PaperLi.lean`).

## Construction ([Li23, Algorithm 3], with the changes listed below)

Input `x, y ∈ {0,1}^d`, advice `α ∈ {0,1}^a`.

1. `x₁, y₁`: prefixes of `ℓ₁ ≈ 0.3 d` bits, encoded injectively into `F_n²` (`n` prime,
   `n² ≥ 2^{ℓ₁}`); `V = IP(x₁, y₁) mod M`, `M = 2^{10 m₀}`, read as `10` blocks of `m₀` bits.
2. `R = advSRcond(V, α)`: `11` rows of `m₀` bits (Theorem 4.4, `AdvCB/Theorem44.lean`).
3. Rows `S_{i,s} = condRow m₀ I s (R_i)` for `i < 11`, `s ∈ {0,1}^{I+1}` (somewhere condenser,
   `Condenser/Schedule.lean`): `N = 11·2^{I+1}` rows of `L_s` bits.
4. `W_{i,s} = linHash(y, S_{i,s})` (the (L2) hash, `S` as seed of rate `0.9`).
5. `Z_{i,s} = acbBits(x, W_{i,s}, ⟨i, s⟩)` (correlation breaker with advice `⟨i,s⟩`,
   `CB/Concrete.lean`), all of the same length `m`.
6. Output `⊕_{i,s} Z_{i,s}`.

## Proof: the chain of fixings

Weights `P = PX ⊗ PY` on `Ω = (X, X') × (Y, Y')`; sides `A = (X, X')`, `B = (Y, Y')`.
Worst-case conditional min-entropy (`WME`) is used where a quantity must survive the split into
parts; average conditional min-entropy (`CondMinEnt`) for `X` (enough for `acbBits_spec`).

1. **IP** (`ip_dev_prob`, `dev_indep_extra`): `V` is close to uniform given `C₁ = (Y₁, Y₁')`.
2. **Fix `C₁`** (`wme_fix`, B side): `Y` keeps `WME ≥ 0.9d - 2ℓ₁ - s` given `C₁`.
   `X` has `WME 0.9d` given `C₁` (`wme_of_indep`).
3. **Cap `V`** (`exists_cap_wme`, A side): `V` has `WME ≥ 10 m₀ - 2` given `C₁`.
4. **Split** (`nmsc_split` with Theorem 4.4): parts `P_j = P·h_j(A, C₁)`, `j < 11`; in part `j`,
   `R_j` has `WME ≥ β m₀` given `(R'_j, C₁)`.
5. **Condense** (`cond_rate` with `w = law P_j (R'_j, C₁)`): selector `G(R_j, (R'_j, C₁))`;
   parts `P_{j,s} = P_j·[G = s]`; the row `S_{j,s}` has rate `0.9` relative to `w`.
6. **Remove light fibres** (`drop_light`): `S_{j,s}` has `WME ≥ 0.9 L_s - e` given
   `Z_A = (C₁, R'_j)`. Remove the parts of mass `< 2^{-e}` (there are `N` parts).
7. **Fix `W'_{j,s}`** (B side given `Z_A`, since `S'_{j,s}` is a function of `R'_j`): `wme_fix` for
   `Y`; `S_{j,s}` keeps its `WME` (`wme_other`).
8. **Hash with a weak seed** (`ext_step_weak`): `W_{j,s}` is close to uniform given
   `(S_{j,s}, A, Z_A, W'_{j,s})`, hence given `Z_B = (Z_A, W'_{j,s}, S_{j,s})`.
9. **Fix all other rows `S_{i,s'}`, `S'_{i,s'}` and `Z'_{j,s}`** (A side given `Z_B`):
   `W_{j,s}` keeps its distance (`dev_add_other`); `X` loses their lengths (`cme_step_*`).
   Now every `W_{i,s'}`, `W'_{i,s'}` is a function of `(B, Z₀)`.
10. **Correlation breaker** (`acbBits_spec`, sides `(A, Z₀)`, `(B, Z₀)`, `markov_with_cond`):
    `Z_{j,s}` is close to uniform given `Z₀`, the `2N - 2` other outputs (copies with advice
    `≠ ⟨j,s⟩`) and `B`.
11. **Output**: the output is `Z_{j,s}` shifted by a function of the conditioning
    (`dev_shift`), and `(cb(X', Y', α'), Y, Y')` is a function of it (`dev_comp_le`).
12. **Sum over the parts** (`dev_sum`, `dev_le_weights`): the error is the sum of the parts'
    errors plus the removed mass.

## Differences from [Li23]

* Raz's extractor (Thm 2.21) is replaced by the (L2) hash with a weak seed of rate `0.9`
  (`dev_ext_weak`); this needs the seed rate `> 3/4`, which the condenser gives.
* Convex combinations are splits of the weights (`nmsc_split`, the selector of `cond_rate`).
* Worst-case conditional min-entropy is used for `V`, `R_j`, `S_{j,s}` and `Y`.
* All constants are explicit functions of the constants of Theorem 4.4 and of the condenser;
  `C` and `cv` are existential (as in [Li23]).

## Files

| File | Content |
|---|---|
| `Wme.lean`, `Tools.lean`, `Cap.lean`, `NMSC.lean`, `Step.lean` | worst-case min-entropy, Lemma 2.24 (`wme_fix`), cap, split along Theorem 4.4, weak-seed step |
| `Part.lean` | steps 7-11 for one part (`part_bound`); the output map `cbOut` |
| `Row.lean` | steps 5-6 and the sum over condenser branches (`row_bound`) |
| `Global.lean` | steps 1-4 and 12 (`chain_bound`) |
| `IPBits.lean` | the inner product on bit strings (`ipOut`, `ip_bits_dev`, Li23 Thm 2.20) |
| `Strong.lean` | the sum of `IsStrongCB` is a distance from uniform under `PX ⊗ PY` |
| `Family.lean` | constants, parameters as functions of `d`, **the function `liCB`** |
| `Bounds.lean`, `Asym.lean`, `Eventual.lean` | bounds on the parameters; every error term is `≤ 2^{-γd}` and every inequality of the chain holds for all large `d` |
| `Spec.lean` | `liCB_strong`, `liCB_spec` (Lemma 5.1 for `liCB`), **`liFam : CBFam liC liCv`**, `correlationBreaker_li` |
| `PaperLi.lean` | `Paper.theorem_4_3_closed`, `Paper.theorem_2_8_closed` (both functions named: `liFam`, `hashFam`), `Paper.theorem_2_8_li`, `Paper.theorem_4_3_li` (Theorems 2.8 and 4.3 for `paperExt liFam F2`), `Paper.theorem_2_8_exists_li`, `Paper.theorem_4_3_exists_li` (no hypothesis) |

## The parameters (`Family.lean`)

`β44, m44`: constants of Theorem 4.4. `βc = min β44 (1/20)`, `lvI` from `exists_levels`
(`δ = β = βc`). `N = 11·2^{lvI+1}` rows, `tC = 2N` copies, advice length `ℓC = lvI + 5`.
`m0 = ⌊d / (1000N)⌋`, `bb = lvA m0 lvI`, `rh = ⌊(bb+1)/8⌋`, `uh = ⌊(bb+1)/4⌋`,
`uu = ⌊rh / Ku⌋` (output length, linear in `d`), `hh = ⌊3d/20⌋` (prefix of `y` for the inner
product, so `0.9d - (d - 2hh) ≈ 0.2d`), `μ = ⌊67 β44 m0⌋`. In the proof: `s1 = s7 = d/100`,
`e2 = e3 = d/1000`, `e1 = (bb+1)/100`, `ℓ₁ = 4hh`.

`liCB d a x y α = cbOut(x, y, rows)`, `rows = rowsOf m0 lvI (advSRcond m0 a μ (ipOut hh m0 x y₁) α)`,
`y₁` = the first `2hh` bits of `y`.

## Remarks for the reader

* The constants `β44`, `m44`, `lvI`, `liD0`, `γ`, `liC`, `liCv` are given by `Classical.choose` of
  existence statements (Theorem 4.4, `exists_levels`, "eventually in `d`"): they are fixed real
  numbers, but Lean does not compute them. `liC` is very large.
* Binary notation: the encodings inside the construction are explicit binary maps: `encB`
  (`AdvCB/Theorem44.lean`, the number with the binary digits of `y` then of `α`), `embB` (the
  binary digits of the output of the extractor), `ipEquiv` (`IPBits.lean`, the `10 m₀` binary
  digits of the value modulo `2^{10m₀}`, cut into blocks), `encIP`, `bitsOf`, `bitsNat`. The primes
  are parameters: `Q : LiPrimes` chooses one prime in each window `(2^a, 2^{a+1}]` for each of the
  three uses (`Q.cz` for the extractor of Theorem 4.4, `Q.ip` for the inner product, `Q.cond` for
  the levels of the somewhere condenser), and the proofs use only that each is a prime in its
  window. `liCB`, `liFam` take the least prime in each window (`LiPrimes.least`, via `Nat.find`);
  `liCBP Q`, `liFamP Q` are the construction for any `Q`, with the same constants and `liD0`.
* The fields of the hash inside `liCB` (`linHash`, `LinExt/Hash.lean`) are fixed fields
  `HField b` of size `2^{b+1}` with an encoding `hEnc b` as bit strings that satisfies `XorAdd`,
  chosen by `Classical.choose` from `encodings_exist`. They are NOT parameters (unlike the fields of
  `hashFam`, and of `L`, `K`, `F` in Theorem 4.3): making them parameters would thread a family of
  fields through `CB/` and `Li51/`. Every field of size `2^{b+1}` with such an encoding works in the
  proof; in practice one takes `F_2[X]/(P)` for an irreducible `P` of degree `b + 1`.
* The advice `⟨i⟩` of the rows is `advE`, a fixed injection (chosen, not computed) of the `N` rows
  into `ℓC`-bit strings; any injection works. The relabelling `Fin tC ≃ Bool × rows` is only used in
  the proof.
* `liCB` and its length do not depend on `ε`: one function works for every `ε ≥ 2^{-d/liC}`.
* `PaperLi.lean` applies the theorems
  `theorem_4_3`, `theorem_2_8`, `theorem_4_3_exists`, `theorem_2_8_exists` to `liFam`.
* Running times are not stated in Lean.
