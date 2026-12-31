# Continuously non-malleable codes in three split states, in Lean 4

This repository contains the Lean 4 formalization of the paper

> Daniele Venturi. *Continuously Non-Malleable Codes in Three Split States*. Cryptology ePrint Archive, Paper [2026/3687](https://eprint.iacr.org/2026/3687),
> version of December 30, 2026.

A non-malleable code encodes a message so that a tampered codeword decodes either to the original message
or to an unrelated one. In the split-state model the codeword has several states, and the adversary tampers
with each state independently. In the continuous setting, it tampers many times with the same codeword. The paper
shows that three states are necessary and sufficient against unbounded adversaries. All numbers of theorems, here and
in the Lean files, are those of the version of the paper named above.

## What is proved

* **The explicit code** (Theorem 4.3). A code with three states is continuously non-malleable against the
  super-strong oracle, with error `ε(q) = min{1, 2^{1-k} + 10q·2^{-2k}}` for messages of `k` bits and `q`
  queries. In case (a), `k` is linear in the length `n` of a state. In case (b), whose construction needs no large prime, `k = Θ(n/log n)`.
* **The random code** (Theorem 5.2). A random sparse partial Latin square gives such a code, with explicit constants.
* **Lower bounds** (Appendix B). For instance, two states are not enough.
* **Leakage** (Appendix A.6). A code that is secure for `2q+1` queries with error `ε`, against the strong or the super-strong oracle,
  tolerates `λ` bits of adaptive leakage from the single states, for `q` queries and with error `2^λ ε`. This applies to the codes above.
  On the other hand, for every secure code with three states, the leakage of the shortest state and of one more bit is enough for an attack.
* **The general method** (Theorem 3.8), and the equivalence with simulation-based security (Proposition A.3).

There is no `sorry` and no additional axiom: the proofs use only the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`).

### The cited results

The random code, the lower bounds and the general method assume nothing. The proof for the explicit code cites four
results from the literature:

| | Result | In Lean |
|---|---|---|
| (T1) | non-commutative Balog–Szemerédi–Gowers theorem [Tao08] | proved (`taoBSG`) |
| (L1) | correlation breaker [Li23, Lemma 5.1], for case (a) | proved for a variant of Li's function (`liFam`) |
| (L1♭) | correlation breaker [Li17, Lemma 5.3], for case (b) | proved for a variant of Li's function (`cb17Fam`) |
| (L2) | seeded extractor [Li17, Theorem 7.5] | proved for a different extractor (`hashFam`) |

Hence there are two forms of Theorem 4.3:

* `theorem_4_3` and `theorem_4_3_b` hold for all functions with the properties (L1), (L1♭), (L2). For the functions of Li,
  which the paper uses, these properties are hypotheses that Lean does not prove.
* `theorem_4_3_closed` and `theorem_4_3_b_closed` have no such hypothesis. They are about the code that is built from the variants.

The files `Pseudorandom/Li51/NOTES.md` and `Pseudorandom/Li17/NOTES.md` describe the variants and the differences from the
functions of Li. In the variant for (L1), some constants are only proved to exist, and Lean does not compute them.
The variant for (L1) works in prime fields in three places, and the primes are parameters: the
theorems `theorem_4_3_closed_full_primes` and `remark_4_5_closed` hold for every choice of one prime
in each window `(2^a, 2^{a+1}]`, with the same constants (Remark 4.5 for this variant).

### What is not covered

* Running times. Lean defines the encoder, the decoder and the sampler as algorithms and proves that they are correct, but
  it does not prove that they are efficient. The paper proves that they run in polynomial time for the code built from the
  functions of Li, in case (a) given the prime (Lemmas C.9 and C.23, Theorems C.28 and C.30, Corollary C.31). Its proofs
  use the running times of the cited results (L1), (L1♭) and (L2), and Shoup's algorithm for irreducible polynomials
  [Shoup90].
* Some remarks. The complete list is at the end of [STATEMENTS.md](STATEMENTS.md).

## Build and check

You need [elan](https://github.com/leanprover/elan), which installs the right version of Lean (4.37.1), and about 9 GB of disk.

```
git clone https://github.com/dventuri83/cnmc3-lean-public
cd cnmc3-lean-public
lake exe cache get                  # downloads the compiled Mathlib
lake build                          # checks all the proofs
lake env lean CheckAxioms.lean      # prints the axioms of the final theorems
```

The build took 16 minutes on a machine with 4 cores and 16 GB of memory; one file needs about 6 GB. It prints some linter and deprecation warnings, which do not concern the proofs. The last command fails if a theorem of its list uses a non-standard axiom.

## What to read

Lean checks that the proofs are correct for the statements as they are written in Lean. A reader has to check that these
statements are those of the paper. [STATEMENTS.md](STATEMENTS.md) explains what to compare, gives the Lean name of every numbered result, and
lists the differences between the Lean proofs and those of the paper. The files to read are the following.

| File | Content |
|---|---|
| `CnmcLean/Section2.lean` | the definitions of Section 2, with only Mathlib (about 200 lines) |
| `CnmcLean/PaperTheorems.lean` | the theorems of the paper, with (L1) and (L2) as hypotheses where they are used |
| `CnmcLean/PaperTheoremsFlat.lean` | Theorem 4.3(b) and Corollary C.31, with (L1♭) and (L2) as hypotheses |
| `Pseudorandom/Li51/PaperLi.lean` | Theorems 2.8 and 4.3(a) without these hypotheses |
| `Pseudorandom/Li17/PaperFlat.lean` | Theorem 4.3(b) and Corollary C.31 without these hypotheses |
| `CnmcLean/PaperTheoremsMore.lean`, `Pseudorandom/PaperMore.lean` | stronger forms with all the clauses, the rates, Remark 4.5 |
| `CnmcLean/Leakage/Def.lean` | the definition of security with leakage |
| `CnmcLean/PaperLeakage.lean`, `Pseudorandom/PaperLeakage.lean` | the statements on leakage, and those for Theorem 4.3 without (L1), (L1♭), (L2) as hypotheses |
| `CnmcLean/Remarks/` | the remarks and the examples that are formalized |
| `CnmcLean/Sanity.lean` | sanity checks of the definitions: for instance, the identity code is not secure |

The other files contain the proofs, and the definitions that `STATEMENTS.md` lists.

| Directory | Content |
|---|---|
| `CnmcLean/` (the other files at the top level) | Section 2, Appendix A |
| `CnmcLean/Skeleton/` | the general method: Section 3, Appendix B.1 |
| `CnmcLean/Leakage/` | leakage: Appendix A.6 |
| `CnmcLean/Lower/` | the lower bounds: Appendix B.2 |
| `CnmcLean/Explicit/` | the explicit code: Section 4, Appendix C |
| `CnmcLean/ThreeState/` | the random code: Section 5, Appendix D |
| `Pseudorandom/` | the correlation breakers for (L1) and (L1♭), and the results that they need. The subdirectories have a `NOTES.md` with the sources |

## Use of AI

Claude (Anthropic, Opus 5.5 and 5.6) wrote the Lean code and this documentation, in collaboration with the author. The author compared the
definitions and the final statements with the paper. The proofs are checked by Lean.

## Credits

`Pseudorandom/` contains code from three other projects, all under the Apache License 2.0. Each file that comes from them names its source.

* [lean-bourgain](https://github.com/Command-Master/lean-bourgain) by Daniel Weber: the sum-product and incidence theorems over `F_p`, and
  Bourgain's two-source extractor. We ported it to the present version of Lean and Mathlib.
* [LeanAPAP](https://github.com/YaelDillies/LeanAPAP) by Yaël Dillies and Bhavik Mehta: `Pseudorandom/APAP/` (discrete Fourier analysis), and the proof in
  `Pseudorandom/Additive/BSG.lean`.
* [add-combi](https://github.com/leanprover-community/add-combi) by Yaël Dillies and other contributors: `Pseudorandom/AddCombi/`.

Everything is built on [Mathlib](https://github.com/leanprover-community/mathlib4).

## References

* [Li17] X. Li. Improved non-malleable extractors, non-malleable codes and independent source extractors. STOC 2017; [arXiv:1608.00127](https://arxiv.org/abs/1608.00127).
* [Li23] X. Li. Two source extractors for asymptotically optimal entropy, and (many) more. FOCS 2023; [arXiv:2303.06802](https://arxiv.org/abs/2303.06802) (numbering of v2).
* [Shoup90] V. Shoup. New algorithms for finding irreducible polynomials over finite fields. Mathematics of Computation 54 (1990).
* [Tao08] T. Tao. Product set estimates for non-commutative groups. Combinatorica 28 (2008); [arXiv:math/0601431](https://arxiv.org/abs/math/0601431).
* [Chat16] E. Chattopadhyay. Explicit two-source extractors and more. PhD thesis, The University of Texas at Austin, 2016.
* [Bourgain05] J. Bourgain. More on the sum-product phenomenon in prime fields and its applications. International Journal of Number Theory 1 (2005).
* [Zuckerman07] D. Zuckerman. Linear degree extractors and the inapproximability of max clique and chromatic number. Theory of Computing 3 (2007).

* [Raz05] R. Raz. Extractors with weak random seeds. STOC 2005.
* [BKSSW05] B. Barak, G. Kindler, R. Shaltiel, B. Sudakov, A. Wigderson. Simulating independence: new constructions of condensers, Ramsey graphs, dispersers, and extractors. STOC 2005.
* [CL22] E. Chattopadhyay, J.-J. Liao. Extractors for sum of two sources. STOC 2022.
* [GUV09] V. Guruswami, C. Umans, S. Vadhan. Unbalanced expanders and randomness extractors from Parvaresh–Vardy codes. Journal of the ACM 56(4), 2009.

## Citation

Please cite the paper:

```bibtex
@misc{cryptoeprint:2026/3687,
      author = {Daniele Venturi},
      title = {Continuously Non-Malleable Codes in Three Split States},
      howpublished = {Cryptology {ePrint} Archive, Paper 2026/3687},
      year = {2026},
      url = {https://eprint.iacr.org/2026/3687}
}
```

## Licence

Apache License 2.0, see [LICENSE](LICENSE). The parts that come from the projects above keep their own licence files.
