# The prime-free correlation breaker (L1♭) = [Li17, Lemma 5.3] for an explicit variant of Li's function

The explicit family `cb17Fam : CB17Fam C17 cv17`, with which
`Paper.theorem_4_3_b` holds with no hypothesis. As for (L1) (`Pseudorandom/Li51/`), the function
is a **variant** of Li's construction: same architecture, other seeded extractors, our constants.

[Li17] X. Li, STOC 2017, arXiv:1608.00127v1, Section 5 (construction before Lemma 5.3, proof of
Lemma 5.3, Claims 5.4 and 5.5), Section 4 (NIPM, Theorem 4.2), Section 3 (look-ahead, Lemma 3.1).

## Why a variant: no GUV

Li17 uses the GUV extractor [GUV09] for every strong seeded extractor whose output is longer than
its seed. Our only seeded extractor is the (L2) hash `linHash` (output at most half the seed).
We replace GUV by two facts:

1. **Block extractor** (`Block.lean`): on a source of deficiency `Δ` cut into `t` blocks of
   `m ≥ Δ + k + s` bits, the same seed on every block is a strong `(tm - Δ, t(ε + 2^{-s}))`
   extractor (`blockExt_spec`). It multiplies the output by `t`, but only on sources of rate
   above `1 - 1/t`.
2. The sources that must give long outputs are **nearly uniform**: `Z` (the inner product), and
   two long strings `R♯ = Ext(Y₂, Z_s)`, `S♯ = Ext(X₂, Z_s)` (slice `Z_s` of `Z`).

`X₂, Y₂` (the sources without the slices used by the inner product) have rate below `2/3` after
the slices and their tampered copies are fixed, so they only ever give outputs shorter than the
seed (one hash).

## The construction (variant), inputs `x, y ∈ {0,1}^d`, advice `α ∈ {0,1}^a`

* `ℓ = ⌈log₂ a⌉`, advice padded with `0` to an infinite sequence (rows `i ≥ a` use bit `0`).
* `x = (x₁, x₂)`, `y = (y₁, y₂)`, `|x₁| = |y₁| = 2q`; `z = π(⟨x₁, y₁⟩)`, inner product over
  `𝔽_{2^q}²`, `π : 𝔽_{2^q} → 𝔽₂^{m_z}` additive and onto (`IPF.lean`). `z = (z_c, z_s)`.
* R-chain (look-ahead, `z_c` against `y₂`): `σ₀ = prefix(z_c)`, `r_j = H(y₂, σ_j)`,
  `σ_{j+1} = BH(z_c, r_j)`, for `j = 0, …, 2ℓ`. S-chain: the same with `x₂`, `s_j`, `j = 0, …, ℓ`.
* `R♯ = H(y₂, z_s)`, `S♯ = H(x₂, z_s)`.
* Level 0 (Claim 5.4): `V⁰_i = acbBits(s₀, r₀, α_i)`, the flip-flop of `CB/Concrete.lean` with one
  advice bit and one tampered copy.
* Level `j → j+1` (Step 3, Claim 5.5), `i ∈ ℕ`:
  `V^{j+1}_i = E_s(s_{j+1}, E_r(r_{2j+2}, E_q(V^j_{2i+1}, E_w(r_{2j+1}, slice(V^j_{2i})))))`
  (the NIPM with `L = 2` followed by Li's `Ext(R_{2j+2}, ·)` and `Ext'(S_{j+1}, ·)`).
* Growth (replaces Step 4, `V̂ = Ext''(X, Ext_w(Y, V^ℓ))`): `W₀ = V^ℓ_0`,
  `W_{k+1} = BH(R♯, W_k)` for even `k`, `BH(S♯, W_k)` for odd `k`; each step doubles the length;
  output a prefix of `W_K` (`K` even, so the last source is on the `x` side: strong in `Y, Y'`).

## The proof (worlds)

* World 1: fix `(Y₁, Y₁')`; then `Z, Z'` are on the `X` side, `Z` is close to uniform (inner
  product, strong in `Y₁`). Look-ahead chain: `r_j` is close to uniform given
  `(C, r_{<j}, r'_{<j})` (one `round` per half step). Also `R♯`.
* World 2: fix `(X₁, X₁')`, symmetric: the S-chain and `S♯`.
* World 0: `C₀ = (X₁, X₁', Y₁, Y₁')`; all `r_j, R♯` are functions of `(Y, Y')` and `C₀`, all
  `s_j, S♯` of `(X, X')` and `C₀`. The bounds of worlds 1, 2 carry over (`dev_add_other`, the
  added variables are on the other side). Then level 0, `ℓ` merge levels, the growth steps.
* Merge level (`Merge.lean`): the good row and every row; both NIPM cases (`h = 1`, `h = 2`); each source that is only close to uniform is made a min-entropy source by
  `exists_cap` and the weights are restored at the end (`dev_le_weights'`).
* Conditioning at level `j`: `C_j = (C₀, (r_i, r'_i)_{i ≤ 2j})`, stored with a fixed type by masking
  the indices `i > 2j` (no dependent types along the tree).

## Differences from [Li17]

* Seeded extractors: the (L2) hash `linHash` and the block hash `blockH` (`Ext.lean`) instead of GUV;
  all lengths are our constants (below). `blockH` is used where Li needs an output longer than the
  seed: `BH` in the look-ahead chains (source `z_c`, 8 blocks), `E_s` in the merge (source `s_{j+1}`,
  114 blocks) and the growth (sources `R♯`, `S♯`, 4 blocks).
* Final step: a growth protocol between `R♯ = H(y₂, z_s)` and `S♯ = H(x₂, z_s)` (`Growth.lean`,
  `J + 1` double steps, the row length goes from `aL 0 = 342U` to `aL (J+1) = 330U·4^{J+1} + 12U`)
  instead of `Ext''(X, Ext_w(Y, V^ℓ))`. The output is `W_{J+1}` itself (no prefix).
* Inner product over `𝔽_{2^q}²` (`q = ⌊3d/20⌋`) with an additive projection onto `𝔽₂^{m_z}`
  (`ipZ`, `IPF.lean`, `Ext.lean`): prime-free, as in Li17, but our slices: `|x₁| = |y₁| = 2q`,
  `|x₂| = |y₂| = d - 2q`.
* Level 0: the flip-flop `acbBits` (Chattopadhyay's thesis, Ch. 3) with one advice bit, as for (L1).
* Merge: Li's NIPM with `L = 2` followed by `Ext(R_{2j+2}, ·)` and `Ext'(S_{j+1}, ·)`
  (`mergeRow`), proved for both cases of the advice bit (`merge_good1`, `merge_good2`).
* World transfers: the bounds of worlds 1 and 2 are carried to world 0 by the side-variable argument
  `F` of `chain_spec` (the added variables are on the other side).
* The field `𝔽_{2^q}` of the inner product, the hash fields and their encodings are chosen
  (`HField`, `hEnc`, as in `Li51/`); the statements hold for these choices.
* Constants: `C = C17 = 1.32·10¹³`, output length at least `d/10⁵` (`cv17 = 10⁻⁵`), `d₀ = 1`. Li
  states `C` exists and the output is `d/10`; `CB17Fam` only asks for some `C > 1`, `cv > 0`.

## Parameters (`Family.lean`, `Final.lean`)

With `U = 8⌈log₂(da/ε)⌉ + 64`, `ℓ = ⌈log₂ a⌉`, `J = ⌊log₄(⌊d/400⌋/(5000U))⌋`:
`nR = 7.2·10⁶U`, `nS = 114·11000U`, `aL 0 = 342U`, `m_Z = (ℓ+1)(10nR + 10nS + 40U)`,
`z_c` has `8m_Z` bits, `z_s` has `2(4⌊d/400⌋ + 3U)` bits, `R♯, S♯` have `4⌊d/400⌋` bits.
Every hash has error `2^{-U}`; the common error is `e = 228·2^{-U}`. `cb17_dev` (`Spec.lean`) needs
`U ≥ 64`, `log₂ d ≤ U`, `10¹¹(ℓ+1)U ≤ d`, `5000·U·4^J ≤ ⌊d/400⌋` and
`2^{-U}·10⁵(ℓ+1)9^ℓ ≤ 1`, and gives the error `2^{-U}(458J + 2000 + 15104(ℓ+1)9^ℓ)`; `Final.lean`
derives all of them from `C17·log₂ a·log₂(da/ε) ≤ d`, `a ≥ 2`, `0 < ε < 1/2`, `d ≥ 1`, and bounds
the error by `ε`.

## Files

`Block`, `IPF`, `Tools`, `Merge` (Claim 5.5), `Tree` (the merging tree), `LookAhead` (Lemma 3.1),
`Growth`, `Level0` (Claim 5.4), `Core` (`core_spec`, the abstract construction), `Ext` (block hash,
inner product on bit strings), `Concrete` (naturality: the construction on single inputs, `cbF`),
`Family` (the concrete functions, `cb17`, their extractor properties), `Spec` (`cb17_dev`), `Final`
(`cb17Fam : CB17Fam C17 cv17`), `PaperFlat` (`theorem_4_3_b_closed`, `corollary_C_31_closed`).

Li's own function (with GUV) is not formalized.
