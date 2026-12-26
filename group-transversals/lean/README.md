# Decompositions of group tables into transversals, and their chromatic number

Formal proofs, in Lean 4 with Mathlib, of the main theorems of the article below, for all finite groups and without any
hypothesis.

The table of a group `G` of order `n` has the symbol `xy` in the row `x` and the column `y`. A *transversal* meets every
row, column and symbol exactly once. Let `sigma(G)` be the product of all elements of `G` in the abelianization of `G`.

| Article | Statement, for `n` large | In Lean |
|---|---|---|
| Theorem A | if `sigma(G) = 1`, the number `D` of partitions of the table into transversals satisfies `log D = n^2 (log n - 3 + O(n^-c))`; otherwise there is none | `Groups.main`, part 2 |
| Theorem A, upper bound | the upper bound holds for every Latin square | `Groups.upper` |
| Theorem B | the chromatic number of the table is `n` if `sigma(G) = 1` and `n + 2` otherwise; the number of partitions into that many partial transversals has the same estimate | `Groups.main`, part 4 |
| Theorem C | partial classes with prescribed gaps can be completed if and only if every gap is balanced, and the number of completions has the same estimate | `Groups.main`, part 1 |
| Corollary D | the same estimate for the partitions which contain given disjoint partial transversals of bounded size | `Groups.main`, part 3 |

The main statement is `Groups.main : TheoremMain`, which has the four parts above with one exponent `c`.

- Article: Emma Vine, *Decompositions of group tables into transversals, and their chromatic number*
  ([`../article/group-transversals.pdf`](../article/group-transversals.pdf)). DOI: [doi:10.5281/zenodo.25669100](https://doi.org/10.5281/zenodo.25669100).

A formal proof of a theorem does not certify the text of the article, which has to be read on its own. No human has
reviewed the proof.

## The size of `n`

The constants `c`, `C` and the threshold `n_0` are **not explicit** in the formal statements. The threshold of the proof
is gigantic: according to the article, `n` must have more than ten billion digits. The theorems say nothing about small
groups.

## What is verified and what is not

Verified: the statements of the table above, for all finite groups. The order of the quantifiers is that of the article:
`c` does not depend on the group, nor on the bound `K`.

Not verified:

- Theorem A for the orders `n < n_0`: the article states it for all finite groups and relies there on the theorem of
  Wilcox, Evans and Bray, which is quoted and not formalized.
- The lemma of the article which expresses the condition `sigma(G) = 1` by the Sylow 2-subgroups.
- The lemma on the upper bound for `n + s` classes, in the form in which the article states it: the formal proof has the
  error exponent 1/4 instead of 1/3, which is enough for the theorems.
- The table of values for `n >= 7` (`Groups/Tests.lean` checks orders up to 5), the remarks of the last section, and the
  consequences drawn in the text, including the size of `n_0`.
- The proofs of the article. The formal proof has the same steps, with other details.
- What the article says about the literature.

## Independent audit

A separate AI agent, which had written neither the Lean code nor the article, audited the final working files. The report
is favourable: it compared `TheoremMain` and the new definitions with the article and found them in agreement, apart
from the restriction of Theorem A to large `n`, and it computed exact values for small groups from the statements alone.
The modules were compiled again from an empty directory, the axioms are the three standard ones, and no module was
refused by `leanchecker` (checked on this version or on byte-identical compiled files). No human has reviewed the proof.

The audit was made on the working files, not on this folder. This folder has the same proofs in the module format; one
term of the statement of the chromatic number, `n + 2`, is written as a cast of a natural number.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0). Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

The build of all modules one after the other takes about two and a half to three hours on a desktop computer.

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
| `Groups/` | `Statement.lean`, `StatementMain.lean`, the proofs (`AssemblyGroup.lean` for `main`), tests |
| `Schedules/`, `Sequential/` | finite processes and random perfect matchings, from our earlier work |

See [`NOTICE`](NOTICE). The numbers of lemmas and sections in the comments are those of drafts and need not coincide with
the article.

## Use of AI tools

This work relies heavily on AI systems. The results and the first proofs of the article were found with Astra 6.3.
Claude (Anthropic), used through Claude Code, checked and rewrote them; the Lean code was written with Claude Opus 5.6
and Claude Sonnet 5.6. The author directed the work.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
