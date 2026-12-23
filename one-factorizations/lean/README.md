# The number of one-factorizations of the complete graph

This folder contains a formal proof, in Lean 4 with Mathlib, of an asymptotic formula for the number of
one-factorizations of the complete graph. No published theorem is assumed: apart from Mathlib, everything is proved here.
A one-factorization of `K_{2n}` is a partition of its edges into `d = 2n − 1` perfect matchings, that is, a schedule of a
round-robin tournament for `2n` teams.

> **Theorem.** As `n → ∞`, the number of one-factorizations of `K_{2n}` with numbered matchings is equivalent to
>
> `2^(n−1) · e^(n/2 − 2/3) · (d!² / d^d)^n`, where `d = 2n − 1`.
>
> Without numbering the matchings, it is equivalent to the same expression divided by `d!`.

The formal theorems have no hypothesis, and `#print axioms` shows the three standard axioms of Lean only: `propext`,
`Classical.choice`, `Quot.sound`.

## Enumeration of regular graphs

The proof needs two cases of the asymptotic enumeration of labelled regular graphs. Both were known; they are proved here
so that nothing has to be assumed.

- **Degree `n` on `2n` vertices** (`OneFactorizations/MiddleDegree/`, `MiddleDegree.tendsto_dlt`): an asymptotic
  formula, from an integral representation of the count.
- **Small degrees** (`OneFactorizations/SparseUpper/`, `SparseUpper.card_regs_le_sparse`): the upper bound
  `(1 + o(1)) · (2nk−1)!!/(k!)^(2n) · e^(−(k²−1)/4)` for the number of `k`-regular graphs on `2n` vertices, uniformly for
  `1 ≤ k ≤ 2⌊(2n)^(1/200)⌋`, by switchings in the configuration model. Only the upper bound is needed and proved.

These cases are covered by B. D. McKay and N. C. Wormald, *Asymptotic enumeration by degree sequence of graphs of high
degree*, European J. Combin. 11 (1990), and *Asymptotic enumeration by degree sequence of graphs with degrees
o(n^(1/2))*, Combinatorica 11 (1991); and by A. Liebenau and N. Wormald, *Asymptotic enumeration of graphs by degree
sequence, and the degree sequence of a random graph*, J. Eur. Math. Soc. 26 (2024), 1–40,
[doi:10.4171/JEMS/1355](https://doi.org/10.4171/JEMS/1355). The general theorem of these papers is not formalized here.

## What is proved, and what is not

- Proved in Lean: the formula above (Theorem A of the article), without any hypothesis.
- **Not** formalized: Theorem B of the article (the random round-by-round construction is close in total variation to a
  uniform schedule) and Corollary C (the union of `j` rounds is close to a uniform `j`-regular graph).
- Since its version 2, the article does not assume an enumeration theorem for Theorem A either: its Appendix A proves the
  two cases above on paper.
- In the article, Theorem B when `h < N^(1/200)`, and Corollary C when `j < N^(1/200)` (`N = 2n`, `j` the number of
  rounds, `h` the number of rounds left out), use in addition a theorem of P. Gao, *The number of perfect matchings, and
  the nesting properties, of random regular graphs*, Random Structures Algorithms 62 (2023),
  [doi:10.1002/rsa.21127](https://doi.org/10.1002/rsa.21127).
- The formal proof follows the general architecture of the article, but not every argument, and several of its error terms
  are weaker than those of the article.
- The formula is asymptotic: no rate of convergence and no explicit threshold is stated. It says nothing about small `n`,
  apart from the tests: with unnumbered matchings, `K_4` has 1 one-factorization and `K_6` has 6.
- The work has not been reviewed by an independent human expert.

The article is Emma Vine, *An asymptotic formula for the number of one-factorizations of the complete graph*,
[doi:10.5281/zenodo.25580271](https://doi.org/10.5281/zenodo.25580271).

## Credit

The formula itself had appeared as a numerical prediction: it can be read off numerical work of M. Hasheminezhad and
B. D. McKay, *Factorisation of the complete graph into spanning regular factors*, Adv. in Appl. Math. 146 (2023), 102487,
[doi:10.1016/j.aam.2023.102487](https://doi.org/10.1016/j.aam.2023.102487). They state neither a theorem nor a conjecture in
this case.

The overall plan of the proof of the upper bound follows ideas of Mira, *Counting and exact uniform generation of labeled
Latin squares*, preprint [hexagon:2612.02237v1](https://hexagonmath.org/pdf/2612.02237v1), 14 December 2026 (described on
its page as mainly AI-generated and not verified by a human).

| Ideas taken from Mira | Ingredients specific to the complete graph |
|---|---|
| comparison of the first and the last rounds after a random ordering of the colours; the use of two early blocks to compensate for the last rounds | second moment of the number of schedules of a small regular graph, through `E (per X)^N`; approximate disjointness of two such graphs |
| the role of repeated colours on short cycles | the implementation of this compensation through an entropy inequality |
| Gaussian representation of a matching polynomial and forest interpolation (Appendix A there; the Gaussian identity is that of Divoux and Wang, [arXiv:2610.23755](https://arxiv.org/abs/2610.23755)) | a zero-free disc of radius a power of the degree, and the passage from all matchings to perfect matchings |
| | a bound for the mean deviation of the number of perfect matchings of a random regular graph, uniform over all degrees `≥ N^(1/200)`, through centred moments proved by switchings (for small degrees Gao gives the variance); evaluation of the product of expectations and of the constant |

The Lean proof does not use the forest interpolation. It uses the last bound of the table only summed over the degrees from
`N^(1/200)` to `d − N^(1/200)`.

## The statement

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib, and states `Statement.orderedStatement`
and `Statement.unorderedStatement`. Its two `sorry` are intentional: they are the statements to be proved. The proofs, with
the same names, are in [`Solution.lean`](Solution.lean) (through `Audit/Equivalence.lean`). [`comparator.json`](comparator.json)
describes this pair for Comparator. [`formalization.yaml`](formalization.yaml) records sources, authorship, use of AI and
review status.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the axioms and the statement
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`. The expected axioms are the three
standard ones: `propext`, `Classical.choice`, `Quot.sound`. The script does not compare the definitions of `Challenge.lean`
with those of `Audit/Statement.lean`; this is the role of Comparator.

### Second check by the kernel

`#print axioms` does not reveal a declaration that was added without being examined by the kernel. `check.sh` searches the
sources for the option that allows this. A stronger check submits the compiled code to the kernel once more, with the
program `leanchecker` that comes with Lean. The 94 modules of the proof have been accepted by it, one at a time:

```bash
bash scripts/kernel_check.sh                            # all modules, one after the other
bash scripts/kernel_check.sh OneFactorizations.Final    # one module
```

Do not run `leanchecker OneFactorizations`: it checks all modules at the same time, which can exhaust the memory. Mathlib is
taken as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Audit/` | the same statements, their proofs from the library, small cases |
| `OneFactorizations/Statement.lean`, `Defs.lean`, `Tests.lean` | definitions, existence of a one-factorization, small cases |
| `OneFactorizations/Glue.lean`, `Steps.lean` | entropy identity; intermediate statements and the final argument |
| `OneFactorizations/Common/` | random perfect matchings |
| `OneFactorizations/Entropy/` | entropy inequality, cyclic words, evaluation of the main product |
| `OneFactorizations/GaussEstimate/`, `SmallBlocks/` | concentration for few colours |
| `OneFactorizations/ColourNorm/`, `Inclusion/`, `MeanBound/`, `CentredMoments/` | random regular graphs: edges, norms, moments |
| `OneFactorizations/SaddlePoint/`, `ClusterExpansion/` | zero-free disc for the matching polynomial |
| `OneFactorizations/Cumulants/`, `Variance/`, `MeanExpansion/`, `Sequential/` | comparison of logarithms, mean and variance |
| `OneFactorizations/MiddleDegree/` | the number of regular graphs of degree `n` on `2n` vertices |
| `OneFactorizations/SparseUpper/` | upper bound for the number of regular graphs of small degree |
| `OneFactorizations/RegularGraphs/` | the product of the expectations and the assembly |
| `OneFactorizations/Final.lean` | `oneFactorizations_asymptotic` |

## Origin of the code

The files were written for this project, on top of Mathlib. No code from another formalization is included.

## Use of AI tools

This work relies heavily on AI systems. Astra 6.3 produced the first manuscripts: it contributed to the search for the
proofs, including their main ideas, and to the first version of the text of the article. Claude (Anthropic; the models
Opus 5.6 and Sonnet 5.6, used through Claude Code) was then used to merge and rewrite these drafts, to find new proofs of
the bounds for the centred moments, the norm, the variance and the concentration, to formalize the main theorem and the two enumeration results in Lean,
and to read the arguments critically. The author directed the work. No independent human expert has reviewed it. The
statements above have been checked by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
