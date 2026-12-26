# Intercalates in random Latin squares

This folder contains formal proofs, in Lean 4 with Mathlib, of the main theorems of the article below, without any
hypothesis.

A Latin square of order `n` is an `n x n` array of `n` symbols in which every symbol occurs exactly once in each row and
in each column. An *intercalate* is a subsquare of order 2: two rows and two columns whose four cells contain two symbols
only. The *row by row construction* chooses the rows one at a time, each one uniformly among the permutations which agree
nowhere with the previous rows; it never gets stuck. Let `b` be the integer part of `n^(1/200)`. As `n`
tends to infinity:

| Theorem of the article | Statement | In Lean |
|---|---|---|
| A, limit law | for the number `X` of intercalates of a uniformly random Latin square of order `n`, `(X - n(n-1)/4)/n` converges in law to the centred Gaussian of variance `1/4` | `Intercalates.theoremNormal` |
| A, mean | `E X = n(n-1)/4 + o(n)` | `Intercalates.theoremMean` |
| A, variance | `Var X = (1/4 + o(1)) n^2`, and the mean of `((X - n(n-1)/4)/n)^2` tends to `1/4` | `Variance.theoremVariance`, `Variance.theoremSecondMoment` |
| B(a), rate | there is a constant `c > 0` such that the relative entropy of the first `t` rows of a uniformly random Latin square, with respect to the row by row construction, is `O(n^(-c))`, uniformly in `t <= n - b` (upper bound; the relative entropy is nonnegative, `LatinSeq.relEnt_nonneg`). The proof in the article gives `c = 1/800`; the formal statement does not give a value | `Variance.Rate.entropyRate` |
| B(a), entropy | the relative entropy of the first `t` rows of a uniformly random Latin square, with respect to the row by row construction, tends to zero, uniformly in `t <= n - b` | `LatinSeq.theoremEntropy` |
| B(a), total variation | the same for the total variation distance | `LatinSeq.theoremTV` |
| B(a), `t <= kappa n` | the two statements above for `t <= kappa n`, for every fixed `kappa < 1` | `LatinSeq.theoremEntropyLinear`, `LatinSeq.theoremTVLinear` |
| B(b) | if `k = o(n^(1/3))`, the first `k` rows are close in total variation to a uniformly random `k x n` Latin rectangle (the case `k = 2` is due to Kopfova, Kwan, Montgomery and Petrova; a stronger statement is announced by Mineev and Devin) | `Intercalates.Extra.theoremRows` |
| C (**Allsop and Wanless**) | with probability `1 - o(1)` there is no proper subsquare of any order `m >= 4` | `Intercalates.Extra.theoremSubsquares` |

- Article: Emma Vine, *A central limit theorem for intercalates in random Latin squares*
  ([`../article/intercalates.pdf`](../article/intercalates.pdf)). DOI: [doi:10.5281/zenodo.25650598](https://doi.org/10.5281/zenodo.25650598).

No explicit threshold is stated, and the only rate is the one of the fourth line, with an unspecified exponent `c`; note that
`b = 1` for all `n < 2^200`. A formal proof of a theorem does not certify the text of the article, which has
to be read on its own. The work has not been reviewed by an independent human expert.

## What is not verified

- The value `1/800` of the exponent `c` in Theorem B(a).
- The error terms of the intermediate statements of the article, except in the form needed for the theorems above.
- The numerical data, and what the article says about the literature.

The formal proof has the same architecture as the article, but some arguments differ; the article says where.

Also proved, but not in `Challenge.lean`:

- `GrayCodes.bregmanBound_proved` and `GrayCodes.vdwBound_proved`, two classical bounds for permanents: Brégman's bound, and
  the van der Waerden bound in the weak form `per A >= (d/e)^n`.
- `LatinSeq.numLatin_div_Pz`: the number of Latin squares of order `n` is asymptotic
  to the product, for `j = 1, ..., n`, of the mean number of perfect matchings of a uniformly random `j`-regular bipartite
  graph on `n + n` vertices. The value of this product is not computed.

## Origin of the results and of the proof

**Theorem A was expected.** Lenka Kopfová, Matthew Kwan, Richard Montgomery and Kalina Petrova, *Asymptotic probabilities in
random Latin squares* ([arXiv:2611.24564v2](https://arxiv.org/abs/2611.24564v2), Section 1.5), expect the Gaussian limit and the
variance `(1/4 + o(1)) n^2`. In an update on the same page they report that an AI model seems to be able to answer all the
questions of their list, this one included. We have not seen these proofs and know of no published version of them; we claim no
priority over them.

**Theorem C is not new.** It is a theorem of Jack Allsop and Ian M. Wanless, *Subsquares in random Latin rectangles*
([arXiv:2409.08446](https://arxiv.org/abs/2409.08446)), who prove more: Latin rectangles, and the bound `O(1/n)` for the
probability of the exceptional event. Only the proof given here is different.

**The statement in total variation of Theorem B(a) is not new.** Mira, *Counting and exact uniform generation of labeled
Latin squares*, preprint [hexagon:2612.02237v1](https://hexagonmath.org/pdf/2612.02237v1), 14 December 2026, announces in
Corollary 5.3 that for every `h` with `n - h` tending to infinity the first `h` rows of a uniformly random Latin square are
within `o(1)`, in total variation, of the row by row construction. This covers more rows than Theorem B(a). According to its
page, the preprint is mainly AI-generated and has not been verified by a human. We have not verified its proofs, and no
statement of it is used as a hypothesis here.

What we have not found there is that the **relative entropy** tends to zero (in the preprint, the relative entropy of a
modified construction is shown to be bounded).

The proof of Theorem B(a) owes much to this preprint. The following is taken from it, sometimes with a different proof:

| In this folder | Counterpart |
|---|---|
| `LatinSeq/Comparison/`: comparison of `log Z` for some rows of a Latin square and for a random regular graph, through cyclic words in which every row is repeated | Mira, Section 2.2 and Lemma 2.1; the same statement and essentially the same proof |
| `LatinSeq/ZeroFree/`, with `OneFactorizations/ClusterExpansion/` and `SaddlePoint/`: Gaussian representation, passage to perfect matchings by a Gamma variable | Mira, Appendix A; the Gaussian and Gamma identities are those of Divoux and Wang, *The maximum number of Hamiltonian cycles in tournaments*, [arXiv:2610.23755](https://arxiv.org/abs/2610.23755), Lemmas 3.4 and 3.5 and proof of Proposition 3.8 |
| `LatinSeq/Templates/`: reduction of `log Z` to finitely many subgraph counts; forests give constants | Mira, Appendix A and Section 2.2 |
| `LatinSeq/Dense/Conc.lean`: the mean deviation of `Z` has a small sum over the degrees | Mira, Proposition B.1; different proof |
| `LatinSeq/Lower/`: comparison of consecutive degrees along the construction | Mira, Appendix B and Section 5.2; the same losses at each degree, written without a coupling |
| `LatinSeq/TwoBlocks/`: random relabelling to separate two blocks of rows | idea of Mira, Lemma 5.1; different proof |
| `LatinSeq/Entropy/Gain.lean`: paying for the last rows by early blocks | idea of Mira, Sections 3 and 4; the use of two blocks in an entropy inequality is different |
| `LatinSeq.numLatin_div_Pz`: the number of Latin squares is asymptotic to the product of the mean numbers of perfect matchings | Mira, Section 5, who also evaluates the product; not evaluated here |

The rate for the relative entropy, in `Variance/Rate/`, follows the same steps with explicit errors, so that the table also
applies to `Compar.lean`, `Conc.lean`, `LowerB.lean` and `Two.lean` there. The proof of the limit law and of the mean from
Theorem B(a), in `Intercalates/`, and the rest of the proof of the variance, in `Variance/`, do not use this preprint.

**Code of a third party.** The proof of the variance uses the van der Waerden bound. The 22 Lean files of `GrayCodes/VdW/` are
**not original**: they are adapted from
[`nimaanari/formalization-beyond-bethe`](https://github.com/nimaanari/formalization-beyond-bethe) (commit `325cda6`, copyright
(c) 2026 Nima Anari, Apache License 2.0), which contains Gurvits's Bethe lower bound for the permanent. They were adapted for the
folder `gray-codes` of this repository and are copied here without further change; see [`NOTICE`](NOTICE). `GrayCodes/Bregman.lean`
formalizes a known argument (Schrijver, 1978).

Mineev and Devin, *Resolving Erdős Problem 725* (December 2026, <https://github.com/MrMineev/erdos725>), announce the
asymptotic number of Latin squares with a proof in Lean. No code of theirs is used.

The general scheme of the proof of Theorem B(a) is that of the folder `one-factorizations` of this repository, transposed
from the complete graph `K_N` to the complete bipartite graph `K_{n,n}`. The article gives more references.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its eleven `sorry` are intentional: they
are the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

The definitions are tested on small orders in `LatinSeq/Tests.lean`, `Intercalates/Tests.lean` and
`Intercalates/Extra/Tests.lean`: there are 1, 2, 12, 576 Latin squares of order 1, 2, 3, 4; for `n = 4`, 144 of them have 12
intercalates and 432 have 4; the two laws of Theorem B coincide for `n = 2, 3` and differ for `n = 4`.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Compiling the 212 files one at a time, with Mathlib already compiled, took 72 minutes in total (sum of the times of the
files, `lean` being called directly, on a computer with 32 GB of memory where other programs were running). Lake compiles
several files at the same time; its time was not measured.

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`.

A stronger check submits the compiled code to the kernel once more, with the program `leanchecker` that comes with Lean,
one module at a time:

```bash
bash scripts/kernel_check.sh                                  # all modules, one after the other
bash scripts/kernel_check.sh Intercalates.TheoremNormal       # one module
```

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `LatinSeq/Statement.lean` | definition of a Latin square, the two laws, Theorem B(a) |
| `Intercalates/Statement.lean`, `Intercalates/Statement2.lean` | Theorem A, limit law and mean; Theorems B(b) and C |
| `Variance/Statement.lean` | Theorem A, variance |
| `Variance/Rate/Steps.lean` | Theorem B(a), rate: the definition `EntropyRate`; the other definitions are intermediate results |
| `LatinSeq/` | proof of Theorem B(a): `Steps.lean` states the intermediate results, `Main.lean` and `Theorem.lean` assemble them |
| `Intercalates/` | proof of Theorem A, limit law and mean: `Steps.lean` states the intermediate results, `TheoremNormal.lean` and `TheoremMean.lean` conclude |
| `Intercalates/Extra/` | proofs of Theorems B(b) and C |
| `Variance/` | proofs of the rate in Theorem B(a) (`Rate/`) and of Theorem A, variance: `Steps.lean` and `Rate/Steps.lean` state the intermediate results, `Main.lean` and `TheoremVariance.lean` assemble them |
| `Discrepancy/` | random matchings of an almost complete bipartite graph: prescribed edges, removal of a vertex (see [`NOTICE`](NOTICE)) |
| `GrayCodes/` | the two classical bounds for permanents (see [`NOTICE`](NOTICE)) |
| `Schedules/` | finite processes: a central limit theorem for martingales, the Azuma inequality, a limit theorem from small subfamilies |
| `OneFactorizations/` | unmodified copies of files of one-factorizations/lean of this repository (see [`NOTICE`](NOTICE)) |

The numbers of lemmas and equations in the comments are those of drafts and need not coincide with the article.

## Use of AI tools

This work relies heavily on an AI system. The statements, their proofs and the Lean code were produced with Claude
(Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code), except for the ideas and arguments credited to others above and in
the article. For the files of `OneFactorizations/` and of `GrayCodes/`, see the READMEs of one-factorizations/lean and of gray-codes/lean in
this repository; for `gray-codes`, Astra 6.3 was also used. The author directed the work.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The files of `GrayCodes/VdW/` are
derived from work under the same license, copyright (c) 2026 Nima Anari; see [`NOTICE`](NOTICE).
