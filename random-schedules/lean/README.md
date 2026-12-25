# A uniform one-factorization and the sequential random construction

This folder contains formal proofs, in Lean 4 with Mathlib, of **the input** of the article below. **The theorems of the
article itself are not formally verified.**

Let `N` be even and `d = N - 1`. A numbered one-factorization of the complete graph `K_N` is a list of `d` perfect
matchings (the rounds) covering every edge once. The *sequential construction* chooses the rounds one at a time, each one
uniformly among the perfect matchings disjoint from the previous ones; it may get stuck. Let `b` be the integer part of
`N^(1/200)`. As `N` tends to infinity:

| Statement | In Lean |
|---|---|
| the relative entropy of the first `d - b` rounds of a uniform numbered one-factorization, with respect to the sequential construction, tends to zero | `Sequential.theoremEntropy` |
| the total variation distance of the two laws of the first `t <= d - b` rounds tends to zero, uniformly in `t` | `Sequential.theoremTV` |
| the same for `t <= kappa N`, for every fixed `kappa < 1` | `Sequential.theoremTVLinear` |
| the sequential construction survives the first `t <= d - b` rounds with probability `1 - o(1)` | `Sequential.theoremSurvival` |

The first statement and the case `t <= kappa N` of the second are Theorem 1.1 of the article. In the definition of the
total variation distance (`tvDist`), the probability that the construction gets stuck is not counted; by the last statement
it tends to zero, so the distance with a failure symbol, as in the article, tends to zero too.

- Article: Emma Vine, *Limit theorems for uniformly random one-factorizations of the complete graph*
  ([`../article/random-schedules.pdf`](../article/random-schedules.pdf)). DOI: [doi:10.5281/zenodo.25642094](https://doi.org/10.5281/zenodo.25642094).

No explicit threshold or rate is stated. The work has not been reviewed by an independent human expert.

**Not verified:** the theorems of the article (limit law of the 4-cycles, sub-factorizations, pairs of rounds, patterns,
maximum over the pairs), its remarks and its numerical computations.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its four `sorry` are intentional: they
are the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

The build takes about 25 minutes with two parallel jobs, once Mathlib is downloaded.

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
| `OneFactorizations/` | unmodified copies of files of one-factorizations/lean of this repository (see [`NOTICE`](NOTICE)) |

The proof takes from `OneFactorizations/` the estimate of the relative entropy, which is a step of the proof of the
asymptotic number of one-factorizations, and adds Pinsker's inequality. Section and lemma numbers in comments refer to
earlier articles or drafts.

## Use of AI tools

This work relies heavily on AI systems. The results, their proofs and the Lean code were produced with Claude (Anthropic;
the models Opus 5.6 and Sonnet 5.6, used through Claude Code). The author directed the work.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
