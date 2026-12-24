# The number of two-factorizations of the complete graph

This folder contains a formal proof, in Lean 4 with Mathlib, of an asymptotic formula for the number of
2-factorizations of the complete graph on `N = 2n + 1` vertices. A *2-factor* is a spanning subgraph in which every
vertex has degree two (a disjoint union of cycles covering all vertices). An *ordered 2-factorization* is a partition of
the edges of `K_N` into `n` numbered 2-factors. Let `N₂(N)` be the number of 2-factors of `K_N`.

> **Theorem.** As `n → ∞`, the number of ordered 2-factorizations of `K_{2n+1}` is equivalent to
>
> `e^(−5/12) · (2 N₂(N))^n · (n!/n^n)^N`
>
> and to
>
> `e^(−35/48) · 2^n · (N/π)^(n/2) · e^(−3n/4) · ((2n)!)^n · (n!/n^n)^N`.
>
> Without an order on the factors, the number is the ordered one divided by `n!`.

The vertices are labelled. The formal theorem `TwoFactorizations.mainTheorem` states the two equivalents for ordered
factorizations; it has no hypothesis, and `#print axioms` shows the three standard axioms of Lean only: `propext`,
`Classical.choice`, `Quot.sound`. The division by `n!` is not a separate formal statement.

## What is verified, and what is not

**Theorem A of the article (the theorem above) is verified in Lean. Not every lemma of the article is.** The formal proof
has the same architecture but not every argument. The differences are:

- **Probabilities of prescribed edges.** The bound for a matching of half-edges has a weaker constant, and the error term
  of the inclusion expansion is weaker for dense degrees than in the article about one-factorizations. The bound for the
  probability that a uniform 2-factor contains given edges has one regime, with an unspecified absolute constant.
- **Zero-free disc.** Another route: one of the two Gaussian fields is expanded by Wick's formula, only the other one is
  interpolated, and an induction replaces the forest formula.
- **Taylor coefficients.** The generating function lemmas for the number of 2-factors containing a given graph, including
  the bound on the degree of the polynomials, are not proved: a recursion and finite differences replace them. The form of
  the Taylor coefficients is proved with sums over injective maps, not with homomorphism counts.
- **Concentration.** The rates of the article are not proved: it is shown that the sum of the errors over the degrees
  tends to 0, and the remainder in the expansion at dense degrees is weaker.
- **Small blocks.** Only upper bounds are proved: an inequality replaces the identity for the sum of the squares, and the
  lemma on the cells of half-edges is an upper bound. The Hadamard type bound of the written proof is not used.
- **Lower bound.** No coupling: the coupling lemma and the proposition on typical graphs are not formalized.
- **Dense evaluation.** Carried out with exact probabilities instead of the table of coefficients of the article.
- **Counts of regular graphs.** The article cites two of them. The one in middle degree is proved here; for sparse
  degrees only the upper bound which is needed is proved.

This list comes from a comparison of the statements and of some proofs, not from a line by line reading. A formal proof
of the theorem does not certify the text of the article: the text has to be read on its own.

Also:

- The formula is asymptotic: no rate of convergence and no explicit threshold is stated. It says nothing about small `n`,
  apart from the tests: `K_3`, `K_5` and `K_7` have 1, 12 and 13950 ordered 2-factorizations
  (`TwoFactorizations/SmallCases.lean`, checked by the kernel).
- The work has not been reviewed by an independent human expert.

The article is Emma Vine, *An asymptotic formula for the number of 2-factorizations of the complete graph*
([`../article/two-factorizations.pdf`](../article/two-factorizations.pdf), [doi:10.5281/zenodo.25601442](https://doi.org/10.5281/zenodo.25601442)). The method is that of the article on
one-factorizations, [doi:10.5281/zenodo.25580271](https://doi.org/10.5281/zenodo.25580271), whose plan for the upper
bound follows ideas of Mira, *Counting and exact uniform generation of labeled Latin squares*, preprint
[hexagon:2612.02237v1](https://hexagonmath.org/pdf/2612.02237v1), 14 December 2026.

## The statement

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib and states
`TwoFactorizations.mainTheorem`. Its `sorry` is intentional: it is the statement to be proved. The proof, with the same
name, is reached through [`Solution.lean`](Solution.lean). [`comparator.json`](comparator.json) describes this pair for
Comparator. [`formalization.yaml`](formalization.yaml) records sources, authorship, use of AI and review status.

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
The 72 modules of `TwoFactorizations/` and the modules of `OneFactorizations/` are checked one at a time by

```bash
bash scripts/kernel_check.sh                              # all modules, one after the other
bash scripts/kernel_check.sh TwoFactorizations.Main       # one module
```

Do not run `leanchecker TwoFactorizations`: it checks all modules at the same time, which can exhaust the memory. Mathlib
is taken as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statement with Mathlib only; its proof |
| `TwoFactorizations/Statement.lean`, `Defs.lean`, `SmallCases.lean` | definitions, small cases |
| `TwoFactorizations/Steps.lean`, `Skeleton.lean`, `Main.lean` | intermediate statements, the final argument, the theorem |
| `TwoFactorizations/SmallDegrees.lean`, `Regular.lean`, `TwoFactorCount*.lean` | small degrees, regular graphs, number of 2-factors |
| `TwoFactorizations/SmallBlock*.lean`, `Gauss*.lean`, `TwoBlocks.lean` | the small blocks |
| `TwoFactorizations/ZeroDisc*.lean`, `ZeroFree*.lean` | zero-free disc |
| `TwoFactorizations/Taylor*.lean`, `TemplatesReduction.lean` | form of the Taylor coefficients |
| `TwoFactorizations/Moments.lean`, `Norm*.lean`, `Concentration*.lean` | random regular graphs: moments, norms, concentration |
| `TwoFactorizations/Comparison*.lean`, `Lower*.lean`, `Gain.lean`, `Xw*.lean` | comparison of logarithms, lower bound, entropy |
| `TwoFactorizations/Dense*.lean`, `Product.lean`, `Middle*.lean` | evaluation of the main term and of the constant |
| `OneFactorizations/` | unmodified copy of the part of the library on one-factorizations which is used (see [`NOTICE`](NOTICE)) |

`DenseGen.lean` and `DenseLim.lean` were written by programs. Their correctness rests on the Lean check alone, like that
of every other file.

## Use of AI tools

This work relies heavily on AI systems. The written proof on which the article is based was produced with Neon. Claude
(Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code) was used to read that proof critically and
correct it, to write the article, and to formalize the theorem in Lean. The author directed the work. No independent
human expert has reviewed it. The statement above has been checked by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
