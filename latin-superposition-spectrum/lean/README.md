# The numbers of pairs in superpositions with a given Latin square

Formal proofs, in Lean 4 with Mathlib, of the theorems of the article below.

When a Latin square `J` of order `n` is superposed with a Latin square `K`, let `r(J,K)` be the number of different pairs
of symbols. Which values does `r(J,.)` take for a given `J`? Let `q` be such that the cells of `J` can be divided into
`n + q` partial transversals.

> **Corollary C is proved here ASSUMING a published theorem.** `theoremStrong` has the form `KKMO -> ...`, where `KKMO`
> is Corollary 1.6 of Kang, Kuhn, Methuku and Osthus (arXiv:2010.04183), written in `Challenge.lean` and **not proved
> here**. All the other theorems have no hypothesis.

| Article | Statement, for `n` large | In Lean | Hypothesis |
|---|---|---|---|
| Theorem A | every `r` from `n + 8` to `n^2 - C n (q + sqrt(n log n))` is a value | `Spectrum.theoremChi` | none |
| Theorem A, Remark 1.1 | `n`, `n + 6`, and every `r` from `n + 8` to `n^2 - n^(2 - 10^-6)` | `Spectrum.theoremWeak` | none |
| Theorem B | for `J` the addition table of a prime order, `n+1, ..., n+5` and `n+7` are not values | `Spectrum.theoremSharp` | none |
| Corollary C | every `r` from `n + 8` to `n^2 - n^(5/3 - c)`, `c < 1/96` | `Spectrum.theoremStrong` | **`KKMO`** |
| Corollary D | tables of groups: every `r` from `n + 8` to `n^2 - C n sqrt(n log n)` | `Spectrum.theoremGroups` | none |
| (introduction) | `n + 1` is never a value | `Spectrum.pairs_ne` | none |
| Theorem A.1 | theorem of Asratian and Mirumian (not claimed as new) | `Spectrum.AM.asratianMirumian` | none |

- Article: Emma Vine, *The numbers of pairs in superpositions with a given Latin square*
  ([`../article/latin-superposition-spectrum.pdf`](../article/latin-superposition-spectrum.pdf)). DOI: [doi:10.5281/zenodo.25669187](https://doi.org/10.5281/zenodo.25669187).

A formal proof of a theorem does not certify the text of the article, which has to be read on its own. No human has
reviewed the proof. The constants and the thresholds are not explicit in the formal statements.

## Not verified

- The theorem of Kang, Kuhn, Methuku and Osthus (the hypothesis of Corollary C).
- The bound for the number of partial transversals in the exact form of Remark 1.1: the formal proof has a nearby
  exponent, which is enough.
- Lemma 2.3 of the article as stated: the formal proof uses another argument.
- The numerical searches and the table of Section 6, and the quoted results.

## Independent audit

A separate AI agent, which had written neither the Lean code nor the article, audited the working files: it compared the
statements with the article and found them in agreement, compiled the modules of `Spectrum` again, found the three
standard axioms only, and `leanchecker` accepted the 36 modules of `Spectrum`. No human has reviewed the proof.

The audit was made on the working files, not on this folder. Two things differ here. The bound of Schrijver used by one
step is replaced by the bound of van der Waerden, taken from our folder gray-codes, so that no other file is needed. The
module `Spectrum/PairsNe.lean` was written by the auditor, in an appendix of the report, and added here.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its seven `sorry` are intentional: they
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

| Path | Contents |
|---|---|
| `Spectrum/` | `Statement.lean`, the proofs |
| `Groups/`, `Schedules/`, `Sequential/` | files used from the folder group-transversals (for Corollary D) |
| `GrayCodes/` | the bound of van der Waerden; partly third-party code, see [`NOTICE`](NOTICE) |

## Use of AI tools

This work relies heavily on AI systems. The results and their first proofs were found with Astra 6.3; they were checked
and rewritten with Claude Opus 5.6 (Anthropic), used through Claude Code, which also found the proof of Theorem A.1 given
in the article and Remark 1.1. The Lean code was written with Claude Opus 5.6 and Claude Sonnet 5.6. The author directed
the work.

## License

Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
