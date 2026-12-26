# Statistics of a uniformly random one-factorization of the complete graph

This folder contains formal proofs, in Lean 4 with Mathlib, of **most, but not all,** of the theorems of the article
below, and of the input on which they rest.

Let `N` be even and `d = N - 1`. A numbered one-factorization of the complete graph `K_N` is a list of `d` perfect
matchings (the rounds) covering every edge once. The probabilities below are for a uniformly random one, as `N` tends
to infinity.

| Article | Statement | In Lean |
|---|---|---|
| Theorem A | the number `X` of bichromatic 4-cycles has mean `N(N-1)/8 + o(N)` | `Schedules.theoremMean` |
| Theorem A | `(X - N(N-1)/8)/N` converges in law to the Gaussian of variance `1/8` | `Schedules.theoremNormal` |
| Theorem B | no proper sub-factorization of order at least 6 (orders 3 and 5 are impossible) | `Schedules.theoremNoSubfactorization` |
| Theorem B | the number of sub-factorizations of order 4 is `(1 + o(1)) N/24` | `Schedules.theoremOrderFour` |
| Theorem C (a), in another form | for every `r >= 4`, the unions of any `r` rounds are all edge expanders | `Schedules.theoremUnionsExpand` |
| Theorem C, part of (c) | some three rounds have a disconnected union | `Schedules.theoremUnionsThree` |
| consequence, in another form | for `r >= 4` and `N` large there is a one-factorization whose unions of `r` rounds are all expanders | `Schedules.theoremUnionsExist` |
| Theorem D (a) | two rounds are close in total variation to a uniform pair of disjoint perfect matchings | `Schedules.theoremTwoRounds` |
| Theorem D (b) | the numbers of cycles of lengths `4, ..., 2L` of two rounds tend to independent Poisson variables | `Schedules.theoremTwoRoundsCycles` |
| Theorem 1.1 | relative entropy of the first `d - b` rounds with respect to the sequential construction tends to 0 | `Sequential.theoremEntropy` |
| Theorem 1.1 | total variation distance, first `kappa N` rounds, `kappa < 1` | `Sequential.theoremTVLinear`, `theoremTV`, `theoremSurvival` |

Here `b` is the integer part of `N^(1/200)`. The distance `tvDist` does not count the probability that the sequential
construction gets stuck; `theoremSurvival` says that it tends to zero.

**Not verified:**

- Theorem C as stated, in terms of the eigenvalues of the adjacency matrix: part (a) is proved here only as edge
  expansion (every set `S` of at most half of the vertices has at least `h |S|` edges to its complement, `h = h(r) > 0`);
  part (b) (the unions are not all close to Ramanujan graphs) and the description and the number of the bad sets in
  part (c) are not formalized;
- Theorem D (c) (the number of cycles of two rounds is about `(log N)/2`);
- the theorem on general patterns, the theorem on the largest deficit and the theorem on the maximum over the pairs;
- the remarks and the numerical computations of the article.

- Article: Emma Vine, *Limit theorems for uniformly random one-factorizations of the complete graph*
  ([`../article/random-schedules.pdf`](../article/random-schedules.pdf)). DOI: [doi:10.5281/zenodo.25650733](https://doi.org/10.5281/zenodo.25650733).

No explicit threshold or rate is stated. The work has not been reviewed by an independent human expert.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its thirteen `sorry` are intentional: they
are the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

The build takes about an hour and a half with one job, once Mathlib is downloaded.

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`.

A stronger check submits the compiled code to the kernel once more, with the program `leanchecker` that comes with Lean,
one module at a time:

```bash
bash scripts/kernel_check.sh                          # all modules, one after the other
bash scripts/kernel_check.sh Sequential.Main          # one module
```

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Sequential/Statement.lean` | definitions and statements |
| `Sequential/Main.lean` | proofs |
| `Schedules/Statement.lean`, `Statement2.lean` | definitions and statements of the theorems of the article |
| `Schedules/` | their proofs |
| `OneFactorizations/` | unmodified copies of files of one-factorizations/lean of this repository (see [`NOTICE`](NOTICE)) |

The proofs in `Schedules/` compare the uniform law with the sequential construction (`Sequential/`), and study the
latter with switchings and finite martingales. They differ from the written proofs in several places; this folder does
not certify the text of the article.

The input takes from `OneFactorizations/` the estimate of the relative entropy, which is a step of the proof of the
asymptotic number of one-factorizations, and adds Pinsker's inequality. Section and lemma numbers in comments refer to
earlier articles or drafts.

## Use of AI tools

This work relies heavily on AI systems. The results, their proofs and the Lean code were produced with Claude (Anthropic;
the models Opus 5.6 and Sonnet 5.6, used through Claude Code). The author directed the work.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
