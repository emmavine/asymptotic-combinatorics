# Counting resolutions of projective and affine geometries, and of triple systems with an abelian quotient

Formal proofs, in Lean 4 with Mathlib, of the main theorems of the article below, without any hypothesis.

A *resolution* of a triple system is a partition of its blocks into classes such that in each class every point lies on
exactly one block. A *zero-sum system* consists of triples with sum zero of a finite abelian group.

| Article | Statement | In Lean |
|---|---|---|
| Theorem A | the number of resolutions of `PG(2d-1, 2)` and of `AG(d, 3)`, `N` points, is `exp(N(N-1)/6 (log(N/2) - 3 + O(N^-c)))` | `Resolutions.main`, part 2 |
| Theorem B | in large zero-sum systems, classes with prescribed gaps exist if and only if the two necessary conditions hold, and their number is estimated | `Resolutions.main`, part 1 |
| Corollary C | for large `d` the lines of `PG(2d, 2)` need exactly `2^(2d) + 2` classes of disjoint lines, and the number of such partitions | `Resolutions.main`, part 3 |
| prescribed lines | the same estimate for the resolutions of the two geometries which contain given disjoint lines of bounded size | `Resolutions.main`, part 4 |
| upper bound | every Steiner triple system with `N` points has at most `exp(N(N-1)/6 (log(N/2) - 3) + O(N^(7/4)))` resolutions | `Resolutions.SteinerP.upperSteiner` |

The chromatic index of `PG(2d, 2)` is that of part 3, for large `d`.

- Article: Emma Vine, *Counting resolutions of projective and affine geometries, and of triple systems with an abelian quotient*
  ([`../article/abelian-resolutions.pdf`](../article/abelian-resolutions.pdf)). DOI: [doi:10.5281/zenodo.25669021](https://doi.org/10.5281/zenodo.25669021).

A formal proof of a theorem does not certify the text of the article, which has to be read on its own. No human has
reviewed the proof.

## The size of the orders

The constants and the thresholds are **not explicit** in the formal statements. The thresholds of the proof are gigantic
(the article says more than ten billion digits). The theorems say nothing about small geometries, apart from the exact
values for `PG(3, 2)` and `AG(2, 3)` checked in `Resolutions/Tests.lean`.

## What is verified and what is not

Verified: the statements of the table above. The exponent `c` does not depend on the group nor on the bound on the gaps.

Not verified:

- The general criterion (Theorem 2.1 of the article).
- Theorem D (labelled Steiner systems with a spectral gap) and the remark which checks it for the two geometries.
- Corollary E (Netto systems).
- The upper bound with the error `O(N^(-1/3))` of the article: the formal proof gives `O(N^(-1/4))`.
- The upper bound for the hypergraphs of Theorem 2.1.
- The remarks of the last section, the quoted results, and the size of the thresholds.
- The proofs of the article. The formal proof of the theorems has the same steps, for zero-sum systems only.

## Independent audit

A separate AI agent, which had written neither the Lean code nor the article, audited the working files. It compared the
statements with the article and found no difference for the theorems of the table (the upper bound has the weaker error
term given above), compiled the files again from an empty directory, found the three standard axioms only, and
`leanchecker` accepted all modules. No human has reviewed the proof. The audit was made on the working files, not on this
folder, which has the same proofs in the module format, with the three files of statements put together.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its two `sorry` are intentional: they are
the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0). Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

The build of all modules one after the other takes a few hours on a desktop computer. On Windows, run `check.sh` in Git
Bash. It has to end with `== All checks passed`. A stronger check submits the compiled code to the kernel once more:

```bash
bash scripts/kernel_check.sh
```

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Resolutions/` | `Statement.lean`, the proofs, tests |
| `Groups/` | files used from the folder group-transversals |
| `Schedules/`, `Sequential/` | finite processes and random perfect matchings, from our earlier work |

See [`NOTICE`](NOTICE). The numbers of lemmas and sections in the comments are those of drafts and need not coincide with
the article.

## Use of AI tools

This work relies heavily on AI systems. Several tools of the proof go back to notes written with Astra 6.3; the rest of the
article is the work of Claude (Anthropic), used through Claude Code, and the Lean code was written with Claude Opus 5.6
and Claude Sonnet 5.6. The author directed the work.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
