# Hamiltonian pairs of rows in a random Latin square

Formal proofs, in Lean 4 with Mathlib, of the three theorems of the article below, without any hypothesis.

A Latin square of order `n` is an `n x n` array of `n` symbols in which every symbol occurs exactly once in each row and in each
column. Two rows define a permutation of the columns: from a column to its symbol in one row, then to the column which contains
this symbol in the other row. The two rows are a *Hamiltonian pair* if this permutation is a single cycle of length `n`. Let `X_n`
be the number of Hamiltonian pairs of rows of a uniformly random Latin square of order `n`, `X_{n,m}` the number of those among
the first `m` rows, and `mu = e m^2 / (2n)`. As `n` tends to infinity:

| Article | Statement | In Lean |
|---|---|---|
| Theorem A | `E X_n = (e/2) n + o(sqrt n)`, `Var X_n = (e/2 + o(1)) n`, and `(X_n - (e/2) n) / sqrt n` converges in law to the centred Gaussian of variance `e/2` | `HamRows.theoremA` |
| Theorem B | for any `m = m(n) <= n`: if `mu` tends to infinity, `(X_{n,m} - mu) / sqrt mu` converges in law to the standard Gaussian; if `mu` tends to `lambda > 0`, `X_{n,m}` converges in law to the Poisson law of mean `lambda` | `HamRows.theoremB` |
| Theorem C | the number of rows which form a Hamiltonian pair with a given row converges in law to the Poisson law of mean `e` (in Lean: uniformly in the given row) | `HamRows.theoremC` |

The three theorems together are `HamRows.main : TheoremMain`, the statement of [`Challenge.lean`](Challenge.lean).

- Article: Emma Vine, *Hamiltonian pairs of rows in a random Latin square*
  ([`../article/hamiltonian-row-pairs.pdf`](../article/hamiltonian-row-pairs.pdf)). DOI: [doi:10.5281/zenodo.25696817](https://doi.org/10.5281/zenodo.25696817).

A formal proof of a theorem does not certify the text of the article, which has to be read on its own. No human has reviewed
the proof.

## What is verified and what is not

Verified: the statements of the table above. The formal proof contains the tools which the article quotes from two earlier
articles, *intercalates* and *latin-trilinear-norm*, and the identity of Liu for the permutations with a single cycle. The exact
distribution of `X_n` for `n = 2, 3, 4, 5` is computed by the kernel in `HamRows/Tests.lean` and `HamRows/TestsFive.lean`.

Not verified:

- The proofs of the article. The formal proof confirms the three theorems, but it is not a transcription of the sections of the
  article which prove them, and the text of these sections has not been checked formally.
- The remark that the same is true for pairs of columns and for pairs of symbols.
- The data and the remarks of the last section of the article, except for the exact values for `n = 4` and `n = 5`.
- What the article says about the literature.

No rate of convergence is stated, and no constant or threshold is explicit.

## Independent audit

A separate AI agent, which had written neither the Lean code nor the article, audited the working files. It compared the
definitions and the three statements with the article and found them in agreement; Theorem C is slightly stronger in Lean,
because it is uniform in the given row. It computed the exact values for `n <= 5` from the statements alone, and found the three
standard axioms only. `leanchecker` accepted all modules of `HamRows/`. The files, with everything which they import outside
Mathlib, were compiled again from an empty directory. No human has reviewed the proof.

The audit was made on the working files, not on this folder. This folder has the same proofs in the module format, with the
versions of the common files which are published in the other folders of this repository.

## Origin of the results and of the proof

The article describes the related work, and what is due to others: the law of the permutation defined by two rows (Kopfova, Kwan,
Montgomery and Petrova), the announcement of the asymptotic mean and of the law of large numbers for `X_n` (Le), the identity of
Liu and its use together with Hadamard's inequality (Divoux and Wang).

The comparison of a random Latin square with the row by row construction (`LatinSeq/`, `Variance/Rate/`) is taken from
intercalates/lean. Its proof takes several arguments from the preprints of Mira (hexagon:2612.02237v1) and of Divoux and Wang
(arXiv:2610.23755); the README of that folder says which.

**Code of a third party.** The proof uses the van der Waerden bound for permanents. The 22 Lean files of `GrayCodes/VdW/` are
**not original**: they are adapted from
[`nimaanari/formalization-beyond-bethe`](https://github.com/nimaanari/formalization-beyond-bethe) (commit `325cda6`, copyright
(c) 2026 Nima Anari, Apache License 2.0). They were adapted for the folder `gray-codes` of this repository and are copied here
without further change; see [`NOTICE`](NOTICE).

## The statement

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its `sorry` is intentional: it is the statement
to be proved. The proof, with the same name, is reached through [`Solution.lean`](Solution.lean). The same definitions are in
`HamRows/Statement.lean`, `Intercalates/Statement.lean` and `LatinSeq/Statement.lean`.
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml) records
sources, authorship, use of AI and review status.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0). Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statement and the axioms
```

[BUILD-TIME] On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`.

A stronger check submits the compiled code to the kernel once more, with the program `leanchecker` that comes with Lean, one
module at a time:

```bash
bash scripts/kernel_check.sh
```

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statement with Mathlib only; its proof |
| `HamRows/` | `Statement.lean`, the proof (`Assembly.lean` for `main`, `Steps.lean` for the intermediate results), exact values for small orders |
| `Intercalates/`, `Variance/`, `LatinSeq/`, `Schedules/` | random Latin squares, the row by row construction, finite processes: files of intercalates/lean |
| `Spectre/`, `Discrepancy/` | concentration for one random row: files of latin-trilinear-norm/lean |
| `OneFactorizations/`, `GrayCodes/` | analysis and permanents: files of one-factorizations/lean and gray-codes/lean |

See [`NOTICE`](NOTICE). The numbers of lemmas and sections in the comments are those of drafts and need not coincide with the
article.

## Use of AI tools

This work relies heavily on AI systems. A formula for the probability of a single cycle goes back to notes written with
Astra 6.3; the rest of the article is the work of Claude (Anthropic), used through Claude Code, and the Lean code was written
with Claude Opus 5.6 and Claude Sonnet 5.6. The author directed the work.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
