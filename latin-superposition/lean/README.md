# Superposing two Latin squares at random

Formal proofs, in Lean 4 with Mathlib, of Theorem A of the article below, without any hypothesis.

Let `J` and `K` be any two Latin squares of order `n`, and let `U`, `V` be independent uniform permutations of the rows
and of the columns of `K`. Superpose `J` and the square `(x, y) -> K(U x, V y)`, and let `R` be the number of different
pairs of symbols that appear. Let `rho(L) = 4 I(L) / n^3`, where `I(L)` is the number of intercalates of `L`, and

    sigma^2 = e^-1 - 2 e^-2 + rho(J) rho(K) / (2 e^2).

The main statement is `Superposition.theoremA`: the three lines below together.

| Theorem A | In Lean |
|---|---|
| `E R = n^2 (1 - D_n / n!)`, exactly, for every `n` (`D_n`: number of derangements) | `Superposition.theoremMean` |
| `abs(Var R - n^2 sigma^2) <= C n` for all large `n`, uniformly in `J`, `K` | `Superposition.varianceRate` |
| `P((R - E R) / sqrt(Var R) <= t)` tends to the standard normal value, uniformly in `t`, `J`, `K` | `Superposition.normal_uniform` |

`Superposition.mainTheorem` is weaker: it gives the variance only in the form `Var R / n^2 -> sigma^2`, and the normal
law at each point `t` (`Superposition.theoremNormal`).

- Article: Emma Vine, *Superposing Latin squares at random* ([`../article/latin-superposition.pdf`](../article/latin-superposition.pdf)).
  DOI: [doi:10.5281/zenodo.25669168](https://doi.org/10.5281/zenodo.25669168).

A formal proof of a theorem does not certify the text of the article, which has to be read on its own. The work has not
been reviewed by an independent human expert.

An independent audit of the formal proof was made by a separate AI agent, which had written neither the Lean code nor the
article: the statements were compared with the article, the 45 modules of the project and of its dependencies were
compiled again from an empty directory, and `leanchecker` accepted 45 of 45. No human has reviewed the proof. The audit
predates the module `Superposition/Uniform.lean`: the two statements of this module appeared only in an appendix of the
audit, written by the auditor and checked there in Lean. The audit was made on the working files, not on this folder.

## What is verified and what is not

Verified: Theorem A, in the form of the table above.

Not verified:

- Theorems B to F of the article (random `K`, joint law of the numbers of pairs seen exactly `j` times, conjugates of a
  square) and their corollaries.
- **The proof of the normal law in the article.** The statement is proved in Lean by another route: the permutation `V`
  is revealed one value after the other, and a central limit theorem for martingales is applied. The article uses moments.
- The numerical data, and what the article says about the literature.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its five `sorry` are intentional: they
are the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

The definitions are tested on small squares (orders 1 to 4) in `Superposition/Tests.lean`.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0). Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`.

A stronger check submits the compiled code to the kernel once more, with the program `leanchecker` that comes with Lean,
one module at a time:

```bash
bash scripts/kernel_check.sh
```

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Superposition/` | `Statement.lean`, the proofs, tests |
| `Schedules/` | finite processes and the martingale central limit theorem |
| `LatinSeq/`, `Intercalates/` | the definitions of a Latin square and of an intercalate |

See [`NOTICE`](NOTICE). The numbers of lemmas and corollaries in the comments are those of drafts and need not coincide
with the article.

## Use of AI tools

This work relies heavily on AI systems. Theorem A and its first proofs were found by Astra 6.3. They were checked,
simplified and rewritten with Claude Opus 5.6 (Anthropic), used through Claude Code; the proof of the variance with the
error `O(n)` was found with it. The Lean code was written with Claude Opus 5.6 and Claude Sonnet 5.6. The author
directed the work.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
