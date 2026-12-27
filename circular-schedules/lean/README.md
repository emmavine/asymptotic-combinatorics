# Circular orders of the rounds of a random one-factorization

This folder contains a formal proof, in Lean 4 with Mathlib, of the three theorems of the article below, without hypotheses.

| Article | In Lean |
|---|---|
| Theorem A (i): all the degrees of the graph of Hamiltonian pairs are `(1 + o(1)) c sqrt(N)` | `CircularSchedules.theoremDegrees` |
| Theorem A (ii): the adjacency matrix is within `o(sqrt(N))`, in operator norm, of the constant matrix `c / sqrt(N)` | `CircularSchedules.theoremSpectrum` |
| Theorem B (i): almost every one-factorization is sequentially perfect | `CircularSchedules.theoremCircle` |
| Theorem B (ii): whichever round is left out, the others can be grouped in Hamiltonian pairs | `CircularSchedules.theoremGrouping` |
| Theorem C: `log h(F) = (N/2) log N + (log c - 1) N + o(N)` | `CircularSchedules.theoremCount` |

The probabilities are for a uniformly random one-factorization with numbered rounds, `N = 2n`, as `n` tends to infinity.
`CircularSchedules/ArticleForm.lean` deduces the statements in the words of the article: the eigenvalues in Theorem A (ii), the
normalization by `d_0`, the sequence `eps_N -> 0` in Theorem C, and the equality of the probabilities for numbered and for
unordered one-factorizations.

**Verified:** the five theorems and everything they use, including the relative entropy theorem, the facts needed on Hamilton
cycles in sparse graphs, and Bregman's bound. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. `leanchecker`
accepts the 43 modules of the development from which this folder is taken; it was not run on this folder.

**Not verified:**

- the text of the article: the formal proof confirms the theorems, but several steps are different;
- the consequences mentioned after the theorems, for example the number of Hamiltonian pairs;
- the enumeration for `N = 8`, the simulations and the remarks. For `N = 4` and `N = 6` it is proved that all pairs of rounds
  are Hamiltonian.

No rate and no explicit threshold is stated. The numbers of lemmas and propositions in the comments of the code are not those of
the article.

## Article

Emma Vine, *Circular orders of the rounds of a random one-factorization*
([`../article/circular-schedules.pdf`](../article/circular-schedules.pdf)). DOI: [doi:10.5281/zenodo.25696785](https://doi.org/10.5281/zenodo.25696785).

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its `sorry` are intentional: they
are the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0). Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

The build takes a few hours on a desktop computer. On Windows, run `check.sh` in Git Bash. It has to end with
`== All checks passed`. A stronger check submits the compiled code to the kernel once more:

```bash
bash scripts/kernel_check.sh
```

## Contents

`CircularSchedules/` contains the proofs of this work. The other folders are copies of files of our earlier formal proofs;
see [`NOTICE`](NOTICE), also for the code derived from a project of N. Anari.

## Use of AI tools

This work relies heavily on AI systems. The question and a first proposed proof come from unpublished notes written by
Astra 6.3; the article says what is kept from them. The formal proof was written by AI agents (Claude Opus 5.6 and Claude
Sonnet 5.6, Anthropic), used through Claude Code. The author directed the work.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).

## Audit

A separate AI agent (Claude Opus 5.6), which had written neither the formal proof nor the article, compared the formal
statements with the article. This audit is about the working files from which this folder is taken, not about this folder: here
some unused steps are left out, and several names and comments are changed. `CircularSchedules/ArticleForm.lean` was written by the
auditor. The proofs were not reread line by line. No human expert has reviewed this work.
