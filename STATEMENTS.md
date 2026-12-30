# What to compare with the paper

Lean certifies that every proof is correct *for the statement as it is written in Lean*. It cannot
certify that a Lean statement says what the paper says. For this, a person has to read:

1. the definitions in `CnmcLean/Section2.lean` (Section 1 below);
2. the statements of the theorems, and the few definitions that they use besides those of Section 2
   (Sections 2 and 3 below). The main statements are in four files: `CnmcLean/PaperTheorems.lean` (all
   theorems, with the cited results (L1), (L2) as hypotheses), `CnmcLean/PaperTheoremsFlat.lean`
   (case (b) of Theorem 4.3 and Corollary C.31, with (L1♭), (L2) as hypotheses),
   `Pseudorandom/Li51/PaperLi.lean` (Theorems 2.8 and 4.3(a) with no cited hypothesis) and
   `Pseudorandom/Li17/PaperFlat.lean` (Theorem 4.3(b) and Corollary C.31 with no cited hypothesis).
   Further statements are in `CnmcLean/PaperTheoremsMore.lean`, `Pseudorandom/PaperMore.lean` and
   `CnmcLean/Remarks/` (Section 2b below). The definition and the statements on leakage are in
   `CnmcLean/Leakage/Def.lean`, `CnmcLean/PaperLeakage.lean` and `Pseudorandom/PaperLeakage.lean` (Section 2c below).

No other file has to be read. In particular, the definitions of the other files (cells, boxes, good
events, rich cells, …) occur only in proofs. If one of them were different from the paper, then the
Lean proof would be different from the proof of the paper, but the final theorems would still hold.
Section 4 lists the Lean name of every numbered result, and Section 5 the differences in the proofs.

In the paper, `same` and `⊥` are not messages. In Lean this holds by the type `Answer`.

Numbering: this sheet and the comments in the Lean files use the numbers of the paper, in the version that
`README.md` names. A theorem of the paper has its number in its Lean name: `theorem_5_2` is Theorem 5.2.

Reading Lean: `PMF α` is Mathlib's type of discrete probability distributions; in a `do` block,
`let x ← D` samples `x` from `D` and `return y` outputs `y`; `Fin t` is `{0,…,t-1}`; `Option M` is
`M ∪ {⊥}`, with `none` for `⊥` and `some μ` for the message `μ`; `(n : ℝ)` is the number `n` as a real.

## 1. Section 2

| Paper | Lean (`Section2.lean`, namespace `Paper`) | What to look at |
|---|---|---|
| `SD(X;Y)` | `SD` | half of the sum of `\|Pr[X=a]-Pr[Y=a]\|`, for the laws of `X` and `Y` |
| uniform variable on a set | `unif` | probability `1/\|Y\|` on `Y`, and `0` elsewhere |
| `Σ_[t]`, Def. 2.1 | `Word`, `Code` | an alphabet `Sg i` for each state. `correct`: `Dec(Enc(μ))` is always `μ`. The finiteness of the alphabets and `\|M\| ≥ 2` are not in the definition; the theorems assume them where they are needed |
| `F_t`, `f(γ)` | `Tampering`, `Tampering.apply` | one function for each state |
| Def. 2.2, the three oracles | `Kind`, `Answer`, `Flag`, `lastStep`, `oracle` | the order of the steps: flag `dead` gives `⊥`; then `f(γ) = γ` gives `same`; then `Dec = ⊥` gives `⊥` and sets the flag to `dead`; then the last step of the chosen oracle |
| `A^O` | `Algorithm`, `Algorithm.run` | a query, an answer, and then a continuation that depends on the answer; at most `q` queries. Here the output can have any type, and `Adversary` fixes it to one bit |
| adversary `A` | `Adversary` | input `μ₀, μ₁`; the output is one bit; the coins are a distribution on deterministic algorithms |
| Def. 2.3, the game | `Tamper` | `b = false` is `0`, `b = true` is `1` |
| Def. 2.3, the advantage | `Code.advantage` | the absolute difference of the probabilities that the output is `1` (`true`) for `b = 0` and for `b = 1` |
| Def. 2.3(i), (ii) | `Code.IsSecure`, `Code.IsCNM` | all pairs `μ₀ ≠ μ₁` and all adversaries; in (ii) the code and `ε` come before `q` |
| Def. 2.5, CRS model | `CRSCode`, `CRSCode.IsCorrect`, `CRSCode.Tamper`, `CRSCode.advantage`, `CRSCode.IsSecure` | the adversary gets `crs`; correctness is an event on `crs`, for all `μ` at the same time |
| Def. 2.6 | `Bits`, `HasMinEntropy`, `IsNMExt` | `g` or `h` has no fixed point; the two laws have the same second component |

What Lean proves about these definitions (no check needed): deterministic adversaries are enough, and
the advantage is the `SD` of the two output bits (`Code.advantage_eq`) and can be replaced by the
distance of the views (`Code.isSecure_iff_views`, Appendix A.1); security for `q'` queries implies security for `q ≤ q'` (`Code.IsSecure.of_le`); Remark
2.4 (`remark_2_4`); the equivalence with simulation (`proposition_A_3_i`, `proposition_A_3_ii`); a
trivially insecure code is not `(1, ε)`-secure for any `ε < 1` (`idCode_not_secure`, `Sanity.lean`);
adversaries that output any value, with the `SD` of the outputs as advantage, give the same definition
(`Code.isSecure_iff_anyOutput`, `Sanity.lean`). The file `Sanity.lean` also
computes `SD` for three simple pairs of distributions.

## 2. The theorems (`PaperTheorems.lean`)

| Paper | Lean | Remarks |
|---|---|---|
| Remark 2.4 | `remark_2_4` | |
| Theorem 2.8(i), (ii) | `theorem_2_8` | for all functions `F1`, `F2` with the properties (L1), (L2). For the function of Def. C.27. "Exactly `2^{2n-ℓ-2}` pairs" is written as `count · 2^{ℓ+2} = 2^{2n}` |
| Theorem 2.8(i), (ii), existence | `theorem_2_8_exists` | only the definitions of Section 2, and (L1) as hypothesis |
| Theorem 4.3 | `theorem_4_3` | for all functions `F1`, `F2` with the properties (L1), (L2); (T1) is proved. The decoder and the encoder are described in the statement |
| Theorems 2.8 and 4.3 with a uniform threshold | `theorem_2_8_unif`, `theorem_4_3_unif` | as `theorem_2_8`, `theorem_4_3`, with `n₀` chosen before `F1`, `F2`: it depends on them only through bounds `d0`, `n0'` on their thresholds `F1.d₀`, `F2.n₀`. The closed statements follow from these. The same for case (b): `corollary_C_31_unif`, `theorem_4_3_b_unif` |
| Theorem 4.3, existence, and `ε(q) ≤ 2^{4-k}` for `q ≤ 2^k` | `theorem_4_3_exists` | only the definitions of Section 2, and (L1) as hypothesis |
| Theorem 2.8(i), (ii), (iii), closed | `theorem_2_8_closed` (`Pseudorandom/Li51/PaperLi.lean`) | `theorem_2_8` for `F1 = liFam` and `F2 = hashFam KH eH hH`: no cited hypothesis; (iii): the sampler `paperSamp` outputs a uniform pair of (ii) (`Explicit/Sampler.lean`, steps of the proof of Theorem C.28(iii), see item 31). The constant `c` and the threshold `n₀` come first; then the fields of the hash and their bijections (`KH`, `eH`, `hH`) are universally quantified, like `L`, `K`: `n₀` does not depend on them |
| Theorem 4.3, closed | `theorem_4_3_closed` (`Pseudorandom/Li51/PaperLi.lean`) | `theorem_4_3` for `F1 = liFam` and `F2 = hashFam KH eH hH`: no cited hypothesis. **The statement to compare with Theorem 4.3(a)**. The decoder is the algorithm `explicitDec` and the encoder the algorithm `explicitEnc` with the sampler `paperSamp` (Definition 4.2, `Explicit/Algorithms.lean`); the encoder is also uniform on `Γ_μ = Dec⁻¹(μ)` (Lemma C.23). Order of the quantifiers: `∃ c_msg > 0, ∃ n₀, ∀ KH eH hH, …`; neither `c_msg` nor `n₀` depends on the hash fields, as in the paper |
| Theorems 2.8, 4.3 for `liFam` | `theorem_2_8_li`, `theorem_4_3_li` (same file) | for `F1 = liFam` and every `F2` with (L2) |
| Theorems 2.8, 4.3, existence | `theorem_2_8_exists_li`, `theorem_4_3_exists_li` (same file) | no hypothesis |
| Corollary C.31 | `corollary_C_31` (`PaperTheoremsFlat.lean`) | for all functions `F1` with (L1♭) = [Li17, Lemma 5.3] (`CB17Fam`) and `F2` with (L2); `c♭(n) = E/(25n)` is `flC C n` |
| Theorem 4.3(b), without primes | `theorem_4_3_b` (`PaperTheoremsFlat.lean`) | for all functions `F1` with (L1♭) and `F2` with (L2); (T1) is proved; `k = ⌊c♭_msg E⌋`, `E = flE C (3e)`. `Explicit/PrimeFree/NOTES.md` lists the differences |
| Corollary C.31, closed | `corollary_C_31_closed` (`Pseudorandom/Li17/PaperFlat.lean`) | `corollary_C_31` for `F1 = cb17Fam` and `F2 = hashFam KH eH hH`: no cited hypothesis; (iii) for the sampler `paperSampFlat` (`Explicit/PrimeFree/Sampler.lean`); `∃ n₀, ∀ KH eH hH, …` (there is no constant to choose) |
| Theorem 4.3(b), closed | `theorem_4_3_b_closed` (`Pseudorandom/Li17/PaperFlat.lean`) | `theorem_4_3_b` for `F1 = cb17Fam` (a variant of Li's function, `Pseudorandom/Li17/NOTES.md`) and `F2 = hashFam KH eH hH`: no cited hypothesis. **The statement to compare with Theorem 4.3(b)**; decoder and encoder as in case (a), with the sampler `paperSampFlat`; the constant `C` of (L1♭) is `C17 = 1.32·10¹³`. Order of the quantifiers: `∃ c♭_msg > 0, ∃ n₀, ∀ KH eH hH, …`, as in case (a) |
| Theorem 5.2 | `theorem_5_2` | no hypothesis |
| Theorem B.2 | `theorem_B_2` | one statement for the three oracles; at most `1 + ∑_{j ∈ 𝒜'} n_j` queries |
| Corollary B.3 | `corollary_B_3`, `_i`, `_ii`, `_iii` | `\|𝒜'\| ≤ t-3` is written as `\|𝒜'\| + 3 ≤ t` |
| Corollary B.4 | `corollary_B_4_i`, `corollary_B_4_ii`, `corollary_B_4_ii_bits` | `t ≤ 2` instead of `t ∈ {1,2}` |
| Proposition B.5 | `proposition_B_5` | |
| Proposition B.6 | `proposition_B_6`, `proposition_B_6_example` | |
| Corollary B.7 | `corollary_B_7`, `_i`, `_ii` | |
| Proposition A.3 | `proposition_A_3_i`, `proposition_A_3_ii` | |

## 2b. Further statements

These theorems add clauses, remarks and corollaries of the paper.
All of them are in `CnmcLean/PaperTheoremsMore.lean`, `CnmcLean/Remarks/` and `Pseudorandom/PaperMore.lean`.

| Paper | Lean | What to look at |
|---|---|---|
| Theorem 2.8(i)–(iii), for all functions of (L1), (L2) | `theorem_2_8_full` | `theorem_2_8_unif` with (iii): `paperSamp` outputs a uniform pair of (ii). Uniform among the solutions of (C3) in step 3 is part of the definition of the sampler; Gaussian elimination is not formalized |
| Corollary C.31(i)–(iii), for all functions of (L1♭), (L2) | `corollary_C_31_full` | the same, for `paperSampFlat` |
| Theorem 4.3(a), all clauses except the running times, for all functions of (L1), (L2) | `theorem_4_3_full` | `c_msg` is rational; `1 ≤ k` and `c_msg n/2 ≤ k ≤ c_msg n`; `Dec = explicitDec`, `Enc = explicitEnc` with `paperSamp`; uniform on `Γ_μ` (Lemma C.23); `ε(q)`; `ε(q) ≤ 2^{4-k}` for `q ≤ 2^k` |
| Theorem 4.3(b), the same | `theorem_4_3_b_full` | with `E = flE C n` in place of `n` |
| Theorem 4.3 (a), (b), the same with no hypothesis | `theorem_4_3_closed_full`, `theorem_4_3_b_closed_full` | the two theorems above for `liFam`, `cb17Fam`, `hashFam` |
| Theorem 4.3, last paragraph | `rate_4_3`, `rate_4_3_b` | only the definitions of Section 2, no hypothesis. (a): `k ≥ cn`, and `(q, 2^{-cn})`-secure for `q ≤ 2^{cn}`. (b): `c₁ n/log₂ n ≤ k ≤ c₂ n/log₂ n`, and the same with `c₁ n/log₂ n` in place of `cn` |
| Remark 4.5, for the variant of (L1) defined in Lean | `theorem_4_3_closed_full_primes`, `remark_4_5_closed`, `theorem_4_3_closed_primes`, `theorem_2_8_closed_primes`; definitions `PrimeChoice`, `LiPrimes`, `liFamP`, `liPrimesCode` | no hypothesis. The variant uses primes in three places: the extractor of Theorem 4.4 (`advSRcond`), the inner product (`ipOut`) and the levels of the somewhere condenser (`condRow`). `Q : LiPrimes` chooses, for each of the three uses, one prime in each window `(2^a, 2^{a+1}]`. The theorems hold for every `Q`, with the same `c_msg` (resp. `c`), `n₀`, `k` and `ε(q)`; the theorems without `_primes` are the case `Q = LiPrimes.least` (the least prime in each window). `remark_4_5_closed`: as in `remark_4_5`, the adversary may fix any distribution `P` on the choices `Q`; the code whose public string is `Q ← P` is correct and `(q, ε(q))`-secure |
| Remark 4.5 | `remark_4_5`; definitions `CBPrimeFam` (with `sel`, `forPrime`), `primeCode` | hypothesis: (L1) for every allowed prime, with constants that do not depend on the prime. Conclusion: Theorem 4.3(a) for every allowed prime, with the same `c_msg`, `n₀`, `ε(q)`; and security if the adversary fixes any distribution on the allowed primes, from which the prime is sampled. How to find primes is not formalized |
| Remark D.14, the random code | `remark_D_14`; definitions `presLab`, `crsCode` | the string is the table of the decoder, i.e. the points of `Γ` with their labels. The messages are fixed before the string, as in Definition 2.5 |
| Remark D.14, one query | `remark_D_14_attack`, `remark_D_14_attack_crs`; for any number of states: `one_query_attack`, `one_query_attack_crs` | for every pair `μ₀ ≠ μ₁`; strong and super-strong oracle |
| Example after Theorem 5.2 | `example_9984` | failure probability at most `2^{-155}`; `ε(q) < 2^{-128}` for `q ≤ 2^{102}` |
| Theorem C.21 | `theorem_C_21`, `theorem_C_21_closed` | with the bound on `n` of the paper; `few_rich` assumes four inequalities instead |
| Proposition A.3(i), the simulator | `proposition_A_3_i_simulator`, `oracle_uses_Dec_once` | the simulator is `oracleSimulator` (`Simulation.lean`): one sample of `Enc(μ*)` at the start, and in each round one evaluation of the query and one of `Dec` |
| Section 6, rate at most `2/3` | `rate_le` | for codes that are secure for `1 + 3n` queries with some `ε < 1` |

## 2c. Leakage (Appendix A.6)

The file to read for the definition is `CnmcLean/Leakage/Def.lean`.

| Paper | Lean | What to look at |
|---|---|---|
| Def. A.4, the leakage oracle `𝒪^leak_γ` | `leakOracle` | the query is a state `i` and a function `g : Σ_i → {0,1}^{|g|}` of any length `|g|`, which is `l` in Lean. The answer is `⊥` (`none`) if the flag is `dead`. The query does not change the flag |
| Def. A.4, the adversary | `LeakAlgorithm`, `LeakAdversary` | the two kinds of queries in any order; each continuation depends on the answer. The type has the two bounds: `q` for the number of tampering queries, `lam` for the total length of the leakage queries, for every sequence of answers. They are upper bounds: an output is allowed at any time, and `LeakAlgorithm.weaken` increases them. The bounds also count the queries that are answered with `⊥`, as in the paper. The output is one bit |
| Def. A.4, the game `LeakTamper` | `LeakAlgorithm.run`, `LeakTamper` | there is one flag. A tampering query may change it, and both oracles read it. At the start it is `alive` |
| Def. A.4, `(q, λ, ε)`-leakage-secure | `Code.leakAdvantage`, `Code.IsLeakageSecure` | as `Code.advantage` and `Code.IsSecure` |
| Proposition A.5 | `proposition_A_5` (`CnmcLean/PaperLeakage.lean`) | the strong and the super-strong oracle; every alphabet has at least two elements (`Nontrivial`). The hypothesis `ε ≥ 0` of the paper is not needed |
| after Proposition A.5, the weak oracle | `leakage_oracles` | super-strong implies strong, and strong implies weak |
| Proposition A.6 | `proposition_A_6` | the hypothesis is security for `1 + n₁ + n₂ + n₃` queries against the strong or the super-strong oracle, with `ε < 1`; `n_j` is `nbits Sg j`, as in Appendix B.2. The type of the adversary says that it makes `0` tampering queries and leaks `min_j n_j + 1` bits. The advantage is `1` for all `μ₀ ≠ μ₁` and with each of the three oracles |
| paragraph "Our codes", Theorem 4.3, for all functions of (L1), (L1♭), (L2) | `leakage_4_3`, `leakage_4_3_b` | the code is given by `C.Dec = explicitDec …` and `C.Enc = explicitEnc …`, as in `theorem_4_3_full` and `theorem_4_3_b_full`. For each of the three oracles: error `2^λ ε(2q+1)` for all `q`, `λ`; and for `λ = ⌊k/2⌋` (`k / 2`) and `q < 2^{k-1}`, error `2^{4-⌈k/2⌉}` (`(k + 1) / 2`) |
| the same with no hypothesis | `leakage_4_3_closed`, `leakage_4_3_b_closed` (`Pseudorandom/PaperLeakage.lean`) | the two theorems above for `liFam`, `cb17Fam`, `hashFam` |
| the same, `Ω(n)` and `Ω(n/log n)` bits | `leakage_rate_4_3`, `leakage_rate_4_3_b` (same file) | only the definitions of Section 2 and of leakage, no hypothesis |
| paragraph "Our codes", the random code of Theorem 5.2 | `leakage_5_2` | error `2^λ ε(2q+1)` for all `q`, `λ`; and for `λ = ⌊n/192⌋`, error `2^{1-n/128} + 6(2q+1)·2^{-7n/384}` |

What Lean proves about the definition (no check needed): leakage security implies security (`Code.IsLeakageSecure.isSecure`);
larger `q`, `λ` give a stronger notion (`Code.IsLeakageSecure.mono`); a code that is perfectly secure for
`q = 0` is broken by one bit of leakage and no tampering query (`idCode_secure_zero`, `idCode_not_leakage_secure`,
`Leakage/Sanity.lean`).

The proof of Proposition A.5 (`Leakage/Proof.lean`) follows the paper. The reduction is `LeakAlgorithm.reduce`, the check is
`check`, fact (F2) is `oracle_check_correct` and `oracle_check_wrong`, `Y*(γ)` is `realLeak`, the coupling is `run_reduce`
(Case 2: `run_reduce_wrong`), and the equality of the probabilities is `Tamper_reduce`. The adversary of
Proposition A.6 is `leakAttack` (`Leakage/Attack.lean`).

## 3. The other definitions that occur in the theorems

| Object | Lean | File |
|---|---|---|
| words over the alphabets, `𝓑 = 𝓑₁ × … × 𝓑_t` | `Cnmc.Word`, `box` | `Model.lean`, `Skeleton/Knowledge.lean` |
| finite distribution, `H_∞(X) ≥ k` (in the hypotheses (L1), (L2)) | `FinDist`, `HasMinEntropy` | `Explicit/Extractor.lean` |
| the inner product, and its code (Proposition B.6) | `innerProduct`, `innerProductCode` | `Lower/Results.lean` |
| (T1), only in the proof of Theorem 4.3 | `TaoBSG`, `IsApproxGroup` | `Explicit/ApproxGroup.lean` |
| (L1) | `IsStrongCB`, `CorrelationBreaker`; as an object `CBFam` | `Explicit/Cited.lean`, `Explicit/ExtParams.lean` |
| (L2) | `IsSeededExt`, `SeededExtractor`; as an object `IEFam` | same files |
| Def. C.27, `Ext` and its lengths | `paperExt`, `paperP`, `blockR`, `seg`, `prefixBits`, `cat4`; `shα`, `shρ`, `shμ`, `shCie`, `shN1`, `shR`, `shN3`, `shN4`, `shA`, `shEcb`, `shEie` | `Explicit/PaperLayout.lean`, `Explicit/ExtParams.lean` |
| field elements as strings | `XorAdd e`: the bijection `e` sends the bitwise xor to the sum. The polynomial basis is an example | `Explicit/GroupStrings.lean` |
| Definition 4.1: `𝔾`, `ι`, first bit `1` | `SL2`, `iota`, `coord`, `w0`, `cat3`, `FirstOne` | `Explicit/SL2.lean`, `Explicit/GroupStrings.lean` |
| `0^{19k} ‖ μ` | `target` | `Explicit/Reduction.lean` |
| Construction 5.1 | `validSet`, `AgreeTwo`, `dec`, `prob`, `presWeight` | `ThreeState/Construction.lean` |
| valid codeword, Def. B.1, `n_j` | `Code.Valid`, `Code.IsWitness`, `Code.amb`, `Code.ambMsg`, `Code.ambFor`, `nbits` | `Lower/Attack.lean` |
| "never self-destructs before the last query" | `Algorithm.AliveBeforeLast` | `Lower/Attack.lean` |
| simulator, `A^S`, `A^{O_{Enc(μ)}}` | `Simulator`, `Algorithm.runSim`, `withSimulator`, `withOracle` | `Simulation.lean` |

`CorrelationBreaker C cv` holds if and only if a family `CBFam C cv` exists, and likewise for (L2)
(`CorrelationBreaker.fam`, `CBFam.correlationBreaker`, `SeededExtractor.fam`, `IEFam.seededExtractor`).

(T1) and (L2) are proved, in the form in which the paper quotes them: `taoBSG : TaoBSG cTao` with
`cTao = 2^1141`, and `seededExtractor : SeededExtractor (1/10) 12`
(the linearity in (L2) is not part of the statement, see item 22 of Section 5). For (L2), `hashFam : IEFam (1/10) 12`
is a concrete family of functions (`seededHash`), which can be used as `F2` in `theorem_2_8` and `theorem_4_3`.

(L1) is proved for a concrete function: `Prob.Li51.liFam : CBFam liC liCv`, whose functions are
`liCB d a` (`Pseudorandom/Li51/Family.lean`, proof in `Spec.lean`). `liCB` is a variant of Li's
function: the inner product of `x` and a prefix of `y`, the rows of the somewhere condenser of
[Li23, Theorem 4.4] (`advSRcond`), for every row the (L2) hash of `y` with the row as a weak seed
(in place of Raz's extractor) and a correlation breaker with advice for independent sources
(`acbBits`), and the XOR over the rows; `Pseudorandom/Li51/NOTES.md` lists the differences. The
constants `liC`, `liCv` (and those of Theorem 4.4 and of the condenser) are given by
`Classical.choose` of existence statements: they are fixed numbers that Lean does not compute.
Hence `theorem_2_8_closed` and `theorem_4_3_closed` have no cited hypothesis.

`CorrelationBreaker` and `SeededExtractor` only say that functions with these properties exist. For this
reason, `theorem_2_8_exists` and `theorem_4_3_exists` do not say that the extractor and the code are explicit. The
statement on the explicit code is `theorem_4_3`, which describes the code for given functions `F1` and `F2`, and
`theorem_4_3_closed`, which is `theorem_4_3` for the concrete functions `liFam` and `hashFam`.

## 4. The numbered results

| Paper | Lean | File |
|---|---|---|
| Lemma 2.7 | `IsNMExt.mono`, `IsNMExt.plain` | `Explicit/Extractor.lean` |
| Def. 2.6, `Paper.IsNMExt` ⇔ the form used in the proofs | `isNMExt_iff_paper` | `Explicit/NMExtLink.lean` |
| Def. 3.1, 3.2, Lemma 3.3 | `wt`, `cellBot`, `fixSide`, `preSide`, `cbSame`, `cbTo`; `ans_same_iff`, `ans_bot_iff`, `ans_word_iff`, `cellSides` | `Skeleton/Knowledge.lean`, `Skeleton/Lifting.lean` |
| Lemma 3.4 | `lifting` (claim (6): `delta_view_le`; (7): `one_cell`) | `Skeleton/Lifting.lean` |
| Def. 3.5 | `Decoder.imb`; the equality with `\|Y\| · SD(M\|_{C ∈ Y}; U)`: `card_mul_empSD` | `Skeleton/Counting.lean` |
| Lemma 3.6 | `imb_le_card`, `imb_sdiff_biUnion`; for one set: `imb_sdiff` | `Skeleton/Counting.lean` |
| Lemma 3.7 | `holder_small_proj` | `Skeleton/Counting.lean` |
| Theorem 3.8 | `criterion`; (BAL) is its hypothesis `hBAL`; inequality (9) in its proof: `imb_cellBot` | `Skeleton/Criterion.lean` |
| Def. 4.2 | the algorithms: `iotaInv` (`ι⁻¹`), `explicitDec`, `explicitEnc`; the code `Π[ℒ, Ext]` with `Γ_μ`: `piDec`, `piCode` | `Explicit/Algorithms.lean`, `Explicit/Reduction.lean` |
| Theorem 4.3 | `explicit_main`; for any extractor with property (i): `explicit_code` | `Explicit/Explicit43.lean`, `Explicit/Main.lean` |
| Theorem 5.2 | `main3`, `exists_code_cnm` | `ThreeState/Main.lean` |
| Lemma A.1 | `SD_map_le`, `SD_unif_split`, `SD_pair`, `SD_bind_le` | `SD.lean` |
| Lemma A.2, and the fact before it | `prob_bad_le`, `mass_le_of_fiber` | `Explicit/CondEntropy.lean` |
| Proposition A.3 | `simulation_of_game`, `game_of_simulation` | `Simulation.lean` |
| Prop. A.5, A.6 | `Code.IsSecure.leakage`; `leakAttack`, `leakAttack_advantage` | `Leakage/Proof.lean`, `Leakage/Attack.lean` |
| Theorem B.2 | `attack` (the adversary), `attack_spec`, `finish_spec`, `star` (fact (∗)), `attack_theorem` | `Lower/Attack.lean`, `Lower/Results.lean` |
| Cor. B.3, B.4(ii), Prop. B.5, B.6, Cor. B.7 | `count…`, `two_states_attack`, `two_states_crs`, `two_messages`, `count_weak`, `weak_attack`, … | `Lower/Results.lean` |
| Lemmas D.2, D.3, D.4 | `bernstein`, `chernoff`, `decouple`; Lemma D.2 for the labels: `lab_tail` | `ThreeState/RandomSet.lean`, `ThreeState/Decouple.lean`, `ThreeState/Labels.lean` |
| Claim D.5, Def. D.6, Lemma D.7, Claim D.8 | `latin`, `shortPts`, `Good` and `prob_not_good` (event (G4): `prob_G4`), `sizes` | `ThreeState/GoodEvents.lean`, `GoodProb.lean`, `Secure.lean` |
| Prop. D.9, Lemma D.10, Prop. D.11, Lemma D.13 | `latin`, `heavy_le`, `Good.G4`, `sizes` (used in `secure_of_good`), `large_cells`, `cond_LC`, `numerics` | `ThreeState/Secure.lean`, `GoodEvents.lean`, `Numerics.lean` |
| Lemma C.1 | (RH): `RegularHeavy`; (UH): `valid_box_bounds`; (BAL): `regular_bal`; (E): `regular_e` | `Explicit/Regular.lean` |
| Lemma C.2, Def. C.3, Prop. C.5, C.6, C.7 | `latin_box`, `Rich`, `card_ZC`, `card_ZU`, `card_ZR` | `Explicit/LightCells.lean` |
| Theorem C.8 | `reduction` | `Explicit/Reduction.lean` |
| Lemma C.9 | `coord_spec`, `iota_injective`, `mem_image_iota`, `SigOne_subset`, `table_latin`, `card_Kbox` | `Explicit/GroupStrings.lean`, `Explicit/Main.lean` |
| Lemma C.11, Prop. C.12, Prop. C.13 | `sl2_generation`, `sl2_quasirandom`, `mixing` | `Explicit/SL2.lean`, `Explicit/Mixing.lean` |
| Lemma C.14, Theorem C.15, Cor. C.16 | `translation`, `regular_latin`, `regular_table_delta` and `regular_table` | `Explicit/Regularity.lean`, `Explicit/RegularTable.lean` |
| Prop. C.17, Theorem C.21 | `rich_energy`, `few_rich`; without the hypothesis (T1): `few_rich_cTao` | `Explicit/NoRich.lean` |
| Lemma C.18, C.19, C.20 | `conj_normal_form`, `class_mul_class`, `ker_mul`, `ker_card`, `ker_conj` | `Explicit/SL2.lean`, `Explicit/ApproxGroup.lean` |
| Lemma C.23(a), (c) | `card_cls_explicit`, `encoder_exact`; the algorithms `explicitDec`, `explicitEnc` are the decoder and the encoder: `code_algorithmic` | `Explicit/Encoder.lean`, `Explicit/Algorithms.lean` |
| Lemma C.25, C.26 | `seed_lb`, `field_product` | `Explicit/ExtFamily.lean`, `Explicit/FieldProduct.lean` |
| Def. C.27, Theorem C.28(i), (ii) | `paperExt`, `paperPhi`, `modified_extractor` | `Explicit/PaperLayout.lean` |
| Theorem C.28(i), Steps 1–2; Step 3; Step 5; Steps 3–5 together | `extT_nm`; `step3`; `step5`; `steps345` | `Explicit/ModExt.lean`, `Explicit/NMCell.lean` |
| Theorem 2.8 | `extractor_theorem`; (iii): `paperSamp`, `paperSamp_uniform` | `Explicit/PaperLayout.lean`, `Explicit/Sampler.lean` |
| Theorem C.28(iii) | the sampler `blkSamp` for any `IExt` and `blkSamp_uniform` (the number of solutions of (C3) must not depend on `v`, `w`); for the hash: `hashSamp`, `hashSamp_uniform`, `blkSamp_hash_uniform`. This is the case in which `φ` is uniform in `𝓡₁`, i.e. Theorem 2.8(iii); the statement for a fixed `φ` is not formalized | `Explicit/Sampler.lean` |
| Def. C.29, `Ext♭` and its lengths | `paperExtFlat`, `paperPhiFlat` (instances of `flatExt`, `flatPhi`: `paperExtFlat_eq`, `paperPhiFlat_eq`); lengths `flL`, `flσ`, `flE`, `flN1`, `flR`, `flD`, `flN5`, `flA`, `flEcb` | `Explicit/PrimeFree/Layout.lean`, `Explicit/PrimeFree/Params.lean` |
| Theorem C.30(i), (ii) | `modified_extractor_flat`; for any encodings: `flat_family` | `Explicit/PrimeFree/Layout.lean`, `Explicit/PrimeFree/Family.lean` |
| Corollary C.31 | `extractor_theorem_flat`; `c♭(n) = E/(25n)` is `flC`; (iii): `paperSampFlat`, `paperSampFlat_uniform` | `Explicit/PrimeFree/Layout.lean`, `Explicit/PrimeFree/Sampler.lean` |
| Theorem 4.3(b) | `explicit_main_flat` (the proof of Appendix C.6 with `c = c♭(n)`, through `explicit_code`) | `Explicit/PrimeFree/Main.lean` |
| (L1♭), cited in the paper | hypothesis `CB17Fam C cv` (`CorrelationBreaker17`); for a variant of Li's function: `Prob.L17.cb17Fam : CB17Fam C17 cv17` | `Explicit/PrimeFree/Cited17.lean`, `Pseudorandom/Li17/Final.lean` |
| (L1), cited in the paper | hypothesis `CBFam C cv`; for a variant of Li's function: `Prob.Li51.liFam : CBFam liC liCv` | `Explicit/ExtParams.lean`, `Pseudorandom/Li51/Spec.lean` |
| (T1), cited in the paper | `taoBSG`; with its constants: `tao_bsg` (its steps: `BSG.bsg`, `BSG.exists_symmetric`) | `Explicit/TaoBSG.lean`, `Explicit/BSG.lean` |
| (L2), cited in the paper | `seededExtractor`; for the concrete functions: `hashFam`, `seededHash_spec` | `Explicit/SeededExt.lean` |

## 5. Differences between the Lean proofs and the proofs of the paper

The Lean proofs follow the paper: the same main ideas, the same lemmas and the same order of the main steps.
The list below contains all the differences that we know of and that are more than a matter of notation. No bound in a theorem of
`PaperTheorems.lean` depends on them.

**A. Other arguments or another organisation**

1. **Theorem C.28, layout.** Lean first proves the theorem for blocks that are given by abstract
   bijections (`sharp_family`), and then applies it to the layout of Definition C.27 (`paperExt_eq`,
   `modified_extractor`). The name `shN5` counts only the bits of `x_5` outside of `x_2^{(0)}`; `paperN5` is the
   `n_5` of the paper.
2. **Extractors.** In the proofs, distributions on finite sets are real-valued mass functions. The
   equivalence with Definition 2.6 is `isNMExt_iff_paper`.
3. **(H2) in Lemma 3.4 and Theorem 3.8.** The sum over the cells runs over `same` and over all
   `γ̃ ∈ Γ`, including the cells of weight `0`, which give `0`.
4. **Lemma D.13, (N7).** Lean bounds the term `ln m` with the inequality `6 ln m ≤ m^{1/64}` of (N6). The paper uses
   `1 + log m ≤ m/2`.
5. **More general statements.** Lemma C.1 is proved for every `t`; Theorem C.8 for every alphabet with
   `2^n` elements; Theorem C.21 and Corollary C.16 for every group that satisfies the conditions that
   the proof uses (`SL₂(F)` is an instance); the elements of a field are written as strings
   through any bijection that is `F_2`-linear. Lemma C.14 is stated for real functions, which is the case that is used.
6. **Theorem 5.2.** The probability over `(Pres, lab)` is an explicit finite weighted sum (`prob`), and
   `prob_true` proves that the weights sum to `1`.
7. **`c_msg`** is a real number in `theorem_4_3` and `theorem_4_3_closed`. The paper takes it rational, which only matters for
   the algorithms. In `theorem_4_3_full` and `theorem_4_3_b_full` it is rational.
8. **Lemma D.4.** The paper shows that the graph is 2-degenerate. Lean finds the colouring by induction on
    the set of vertices: it removes a vertex with at most one pre-image.
9. **Lemma D.7, `(G1')`.** As in the paper, the sets are grouped by size and the bound is a geometric series. Lean first
    factors the sum over the boxes into the sums over the three sides, and then groups each side.
10. **Proposition C.12.** The paper decomposes `W` into the spaces `W_ψ`. Lean fixes one character `ψ` with
    values `±1`, uses explicit projections onto the eigenspaces, and proves that the `|F| - 1` eigenvectors
    are linearly independent.
11. **Theorem C.28(ii).** The paper counts the solutions of (C1)–(C3) one after the other. Lean counts after
    the bijection that replaces the free block of each input by the value of its polynomial.
12. **Theorem B.2, final phase.** The paper distinguishes three cases (0, 1 or 2 remaining states). In Lean the
    adversary has two cases (a final query, or no query), and the situations without a query are together
    in the lemma `dec_const`.
13. **Lemma A.1.** Part (d) is proved with the probabilities of all events, and not with point masses. For "a secure
    code has close views", the paper takes the best distinguisher, and Lean one adversary for every event.
    In the proofs on the extractor, parts (a)–(c) are not separate lemmas: the sums are manipulated directly.
14. **Lemma 2.7, second claim, and Proposition C.5.** The paper bounds the probability of an event by the
    statistical distance. Lean applies an inequality for test functions (`IsNMExt.test`) to a function with values `±1`,
    and halves. The constants are the same. In Proposition C.5, Lean changes both tampering functions outside of
    the rectangle, and the paper only the first one.
15. **Lemma C.9(a).** The paper finds the number `s` with a coset argument. Lean defines `s` by a formula (`coord`).
16. **Lemma C.18.** The paper finds a cyclic vector by comparing eigenvalues. Lean tests three vectors. The matrix that
    conjugates is the same.

**B. Other intermediate constants, same final bounds**

17. **Theorem C.28(i), error.** Lean bounds `ε_IP` without the factor `1/2`. The paper uses that `d_pol` is bounded by a constant.
    Lean uses only `d_pol ≤ n + 1`, and absorbs this factor by halving the exponent (`error_arith`).
    For the length of the seed, Lean has the constant `3/4` in front of `min{c_v, 1/6} ρ n`. In the theorem, the paper
    has `2^{-Ω(n)}`.
18. **Theorem C.8, Step (4).** The constants are those of the paper, but the inequality is cleared of denominators
    (`xi_bound`).
19. **Corollary C.16.** The paper uses `√(a+b+c) ≤ √a + √b + √c`. Lean compares the squares. `δ_RH` is the same.

**C. Form of the intermediate statements**

20. Lemma 2.7, second claim: `Pr[nmExt(X,Y) ∈ T] ≤ |T|/2^ℓ + ε` for every `T`, which is equivalent to the bound on the
    distance. Lemma A.1(d): if every term is at most `ε`, then so is the mixture. Lemma D.2: the event has
    `>` instead of `≥`. Lemma D.3: only for the sums that are used. Lemma C.26: the inequality is squared, and
    the version with the roles of the inputs exchanged follows by commutativity. Theorem C.21: the hypotheses are the
    four numerical inequalities of its proof, which are checked in the proof of Theorem 4.3.

**D. Results that the paper cites and Lean proves**

21. **(T1).** The proof follows [Tao08]: Balog–Szemerédi–Gowers, the symmetric set of [Tao08, Prop. 4.5], and coverings.
    It is written for finite sets. The constants are not optimized.
22. **(L2).** The statement is that of [Li17, Theorem 7.5], but the extractor is not Li's. Lean uses the first bits of
    `(x₀ + ∑ x_i u^{i+1})·v` over `F_{2^b}`, for the seed `(u, v)`, and the leftover hash lemma. For a fixed seed this function is
    `F_2`-linear, as in the source. As for (L2) in general, Lean does not state the linearity, nor the running time.
23. **(L1) = [Li23, Lemma 5.1].** Proved for a variant `liCB` of Li's function (`Pseudorandom/Li51/NOTES.md`
    lists the differences). The fields inside the function are chosen, not parameters.
24. **(L1♭) = [Li17, Lemma 5.3].** Proved for a variant `cb17` of Li's function without the GUV condenser:
    block hashes in place of GUV, a growth protocol in place of the last extractor, Lean's own constants
    (`C17 = 1.32·10¹³`, output `≥ d/10⁵`). `Pseudorandom/Li17/NOTES.md` lists the differences. The fields
    inside the function are chosen, not parameters.

**E. Case (b) of Theorem 4.3 (Appendix C.8)**

The proof of case (b) is the proof of case (a) with `c = c♭(n)`: `extT_nm`, `extT_count` and
`explicit_code` are reused unchanged. The differences with Appendix C.8 are listed in
`CnmcLean/Explicit/PrimeFree/NOTES.md`:

25. **Readings of (L1♭).** Each makes the hypothesis weaker than Li's statement: the output length is
    only `≥ cv·d` (Li: `⌊d/10⌋`); the advice length is `a ≥ 2` (for `a = 1` the literal condition reads
    `d ≥ 0`); only `d ≥ d₀`.
26. **`σ`** is written `min(ρ/4, ρ/(4C))`, which equals the paper's `ρ/(4c♭_cb)` since `C > 1`.
27. **The error of (L2)** is `ε_ie = 2^{-β_ie n}` with the `β_ie = shCie` of case (a) instead of the paper's
    `β♭_ie = min(15α_ie ρ, ρ/(20c_ie))`. The proof uses only `β_ie n ≥ E` and the length bound, which both
    choices give.
28. **Step 5** uses `E ≥ 1800`, as in the paper. In Lean the hypothesis of the theorem is `E ≥ 2400`, which only
    makes the threshold `n₀` larger.
29. **`n₅`** counts the bits of `x₅` other than the free coefficient, as in case (a) (`paperN5Flat` is the
    paper's `n₅`).
30. **`c♭_msg`** is `1/(3.6·10⁶ c_T)` with `c_T = cTao = 2^1141`, the constant of the proved (T1).
31. **The sampler of Theorem 2.8(iii)** (`blkSamp`, `Explicit/Sampler.lean`) follows the proof of Theorem
    C.28(iii): `φ = (x₁, x̃₂, x₃, y₁, ỹ₂, y₃)` uniform in `𝓡₁` (first bits of `x₁`, `y₁` equal to `1`),
    `z` and `v` computed from it; `x₄` and the other bits of `x₅` uniform, the free coefficient `x₂⁽⁰⁾`
    solved from (C1); `y₄` uniform among the solutions of (C3); the other bits of `y₅` uniform, `y₂⁽⁰⁾`
    solved from (C2). In the sampler of the statements (`paperSamp`, `paperSampFlat`), the choice of a
    uniform solution `y₄` of (C3) is one step of the definition, and Lean does not say how to implement it. The
    paper solves a linear system by Gaussian elimination. For the hash, which is Lean's function for (L2), a separate
    theorem (`hashSamp_uniform`) shows that a formula gives a uniform solution (`hashSamp`: `y₄ = (x₀, t)`
    with `t` uniform, `w'` uniform among the strings that begin with `w`, `x₀ = w'/v* − Σ tᵢ u^{i+1}`,
    `v* = v` if `v ≠ 0` and `1` if `v = 0`). The final statements do not mention this theorem.
    Lean proves that the output is uniform on the pairs of (ii); running times are not formalized.
32. **The decoder and the encoder** of Definition 4.2 are stated as algorithms (`explicitDec`,
    `explicitEnc`); `ι⁻¹(a ‖ c ‖ s)` is the matrix with columns `v = (a, c)` and `w₀(v) + s v`
    (`iotaInv`, which returns `1` if that matrix does not have determinant `1`, a case that does not
    occur on `Σ°` in characteristic `2`). `code_algorithmic` proves that they are the decoder and the
    encoder of the code `Π[ℒ, Ext]` with `Γ_μ = Dec⁻¹(μ)`, which the proof uses.

Not formalized: running times (in Theorem 2.8(iii), Lemma C.23(b) and the running time in (c), Theorem
C.28(iii), Remark C.10, Remark 4.5, Remark D.14, and the efficiency of the simulator in Proposition A.3(i));
the strict-time encoder; Theorem C.28(iii) for a fixed `φ`, and its analogue in Theorem C.30(ii) (Lean proves
that the sampler is uniform for a uniform `φ ∈ 𝓡₁`, which is what Theorem 2.8(iii) needs); Gaussian elimination in the sampler for the paper's own function `IExt`;
Theorem C.24, which the paper only recalls; and the remarks that no proof uses and that Section 2b does
not list.
