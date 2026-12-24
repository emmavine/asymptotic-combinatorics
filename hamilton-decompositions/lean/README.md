# The number of Hamiltonian decompositions of the complete graph

This folder contains a formal proof, in Lean 4 with Mathlib, of an asymptotic formula for the number of Hamiltonian
decompositions of the complete graph on `N = 2n + 1` vertices. A *Hamiltonian decomposition* is a partition of the edges
of `K_N` into `n` Hamilton cycles. It is *ordered* when the cycles are numbered.

> **Theorem.** As `n → ∞`, the number of ordered Hamiltonian decompositions of `K_{2n+1}` is equivalent to
>
> `e^(−5/12) · ((2n)!)^n · (n!/n^n)^(2n+1)`.
>
> Without an order on the cycles, the number is the ordered one divided by `n!`.

The vertices are labelled and the cycles are not oriented. The formal theorem `HamiltonDecompositions.mainTheorem`
states the equivalent for ordered decompositions; it has no hypothesis, and `#print axioms` shows the three standard
axioms of Lean only: `propext`, `Classical.choice`, `Quot.sound`. The division by `n!` is not a separate formal statement.

- Article: Emma Vine, *An asymptotic formula for the number of Hamiltonian decompositions of the complete graph*
  ([`../article/hamilton-decompositions.pdf`](../article/hamilton-decompositions.pdf)). [doi:10.5281/zenodo.25601588](https://doi.org/10.5281/zenodo.25601588).
- Companion article on 2-factorizations, on which it depends. [doi:10.5281/zenodo.25601442](https://doi.org/10.5281/zenodo.25601442).

## What is verified, and what is not

**Theorem A of the article (the theorem above) is verified in Lean. Corollary B (the probability that a random
2-factorization is a Hamiltonian decomposition) is not: the two counting theorems are formalized, not their quotient. Not
every lemma of the article is verified either.** The formal proof has the same architecture but not every argument. The
differences are:

| Article | In Lean |
|---|---|
| Table 1, `N = 9` and `11` | absent; only `K_3`, `K_5`, `K_7` |
| Lemma 3.2, bound `(6/N)^|S|` | weaker constant |
| Lemma 3.3 (1), bound `(8/N)^|S|` | `16/N` for each edge |
| Lemma 4.1 | proved with constants which are only shown to exist |
| Lemma 4.4 (expansion in cycles) | another route: Wick's formula and cofactors, only one field is interpolated |
| Lemmas 5.1, 5.2 (cumulants, homomorphism counts) | sums over injective maps, cumulants factor by factor |
| Proposition 5.4, rates (5.1) and (5.2) | only that the sum of the errors tends to 0; `O(N^(-3/2))` at dense degrees |
| identity (6.1) | an inequality only |
| entry (1) of Section 6, equivalent for the cells without cycle | an upper bound and an exact product, not the equivalent |
| Lemma 7.1, uniformity of the contracted matching | not stated; contraction one vertex at a time |
| Section 7, Fourier inversion and centre | a variant; the same final statement, rate included |
| Section 8, Markov chain and Lemma 8.2 | a majorant function; the same Theorem H |
| Section 9, decoupling | rate `O(N^(-3/200))` for each cell, final statement without rate |
| Section 10.2 (a), martingale and Azuma's inequality | **another proof** (factorial moments and Markov); the statement (a) is not formalized |
| Section 10.2 (b) and Lemma 10.2 | other constants (`|F| ≤ 4M`, `r ≥ 16`, `D = 8k²`, error `O(N^(-3/200))`, bound (10.1) `N^(-6k³)`) |
| Lemma 11.2 (coupling), Proposition 11.3 | absent: no coupling, a weighted law instead |
| Lemma 12.1, orders 3 and 4 | the same values, by exact probabilities, without the table |
| number of regular graphs in middle degree (McKay and Wormald) | proved here, not cited |

For the statements taken from the article on 2-factorizations, see the list of differences in the README of
`two-factorizations/lean`. This table comes from a comparison of the statements and of some proofs, not from a line by
line reading. A formal proof of the theorem does not certify the text of the article: the text has to be read on its own.

Also:

- The formula is asymptotic: no rate of convergence and no explicit threshold is stated. It says nothing about small `n`,
  apart from the tests: `K_3`, `K_5` and `K_7` have 1, 12 and 5760 ordered Hamiltonian decompositions
  (`HamiltonDecompositions/SmallCases.lean` and `SmallCasesK7.lean`, checked by the kernel).
- The work has not been reviewed by an independent human expert.

The method is that of the article on one-factorizations,
[doi:10.5281/zenodo.25580271](https://doi.org/10.5281/zenodo.25580271), whose plan for the upper bound follows ideas of
Mira, *Counting and exact uniform generation of labeled Latin squares*, preprint
[hexagon:2612.02237v1](https://hexagonmath.org/pdf/2612.02237v1), 14 December 2026.

## The statement

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib and states
`HamiltonDecompositions.mainTheorem`. Its `sorry` is intentional: it is the statement to be proved. The proof, with the
same name, is reached through [`Solution.lean`](Solution.lean). [`comparator.json`](comparator.json) describes this pair
for Comparator. [`formalization.yaml`](formalization.yaml) records sources, authorship, use of AI and review status.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statement and the axioms
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`.

### Second check by the kernel

A stronger check submits the compiled code to the kernel once more, with the program `leanchecker` that comes with Lean.
The modules are checked one at a time by

```bash
bash scripts/kernel_check.sh                                 # all modules, one after the other
bash scripts/kernel_check.sh HamiltonDecompositions.Main     # one module
```

Do not run `leanchecker HamiltonDecompositions`: it checks all modules at the same time, which can exhaust the memory.
Mathlib is taken as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statement with Mathlib only; its proof |
| `HamiltonDecompositions/Statement.lean`, `Defs.lean`, `SmallCases*.lean`, `Walecki.lean` | definitions, small cases, existence |
| `HamiltonDecompositions/Steps.lean`, `Skeleton.lean`, `Main.lean` | intermediate statements, the final argument, the theorem |
| `HamiltonDecompositions/SmallDegrees.lean`, `Ham{Count,Forest,Switch}.lean` | Hamilton cycles: number, prescribed edges, switches |
| `HamiltonDecompositions/LemmaH*.lean` | two perfect matchings and a random one |
| `HamiltonDecompositions/SmallBlock*.lean`, `AcyclicCells.lean`, `TwoBlocks.lean` | the small blocks |
| `HamiltonDecompositions/HamRow*.lean`, `RowOne.lean` | probability that a row is a Hamilton cycle |
| `HamiltonDecompositions/Dec*.lean`, `Cross*.lean` | decoupling of rows and columns, collisions between cells |
| `HamiltonDecompositions/HamZero*.lean` | zero-free disc |
| `HamiltonDecompositions/Taylor*.lean`, `TemplatesReduction.lean`, `Concentration*.lean` | Taylor coefficients, concentration |
| `HamiltonDecompositions/Comparison*.lean`, `Lower*.lean`, `Gain.lean`, `Xw*.lean` | comparison of logarithms, lower bound, entropy |
| `HamiltonDecompositions/Dense*.lean`, `Product.lean`, `Consistency.lean` | main term and constant, checks of the hypotheses |
| `OneFactorizations/`, `TwoFactorizations/` | unmodified copies of the parts of the two earlier libraries which are used (see [`NOTICE`](NOTICE)) |

The "first written proof" mentioned in comments, with its section numbers, is the draft from which the formalization
started. Its numbering is not that of the article.

## Use of AI tools

This work relies heavily on AI systems. The written proof on which the article is based was produced with Neon. Claude
(Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code) did the rest: it read that proof critically and
corrected it, wrote the article, found new proofs of some statements (in particular for the decoupling of rows and columns
and for the collisions between cells), and formalized the theorem in Lean. The author directed the work. No independent
human expert has reviewed it. The statement above has been checked by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
