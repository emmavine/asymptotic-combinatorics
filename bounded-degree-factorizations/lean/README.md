# Factorizations of the complete graph with at most two factors of unbounded degree

This folder contains formal proofs, in Lean 4 with Mathlib, of an asymptotic formula for the number `R(d)` of partitions
of the edges of the complete graph `K_N` into numbered spanning subgraphs `G_1, ..., G_r`, where `G_i` is `d_i`-regular
and the vertices are labelled. The list `d` is *admissible* when the `d_i` are positive, `d_1 + ... + d_r = N - 1` and
every `N d_i` is even. Let `W(s) = (s!/s^(s/2))^N`, `c = sqrt(2) e^(1/4)`, `u(s) = -1/4 + 1/(12 s)` and
`Phi(d) = c^(r-1) W(N-1) / (W(d_1) ... W(d_r))`.

> **Theorem A.** For every fixed `D`, uniformly over the admissible lists that satisfy (i) at most two degrees exceed
> `D`, whatever their values, or (ii) the degrees exceeding `D`, the largest one excepted, add up to at most
> `2 N^(1/150)`:
> `R(d) = Phi(d) exp( (u(d_1) + ... + u(d_r))/N + o(1) )`.

> **Corollary B.** This holds uniformly over all admissible lists with every `d_i <= D`.

> **Corollary C.** Among the lists of Theorem A, those with `r = o(N)` satisfy `R(d) = (1 + o(1)) Phi(d)`, as conjectured
> by Hasheminezhad and McKay (Conjecture 1.2 of arXiv:2206.12792) for all admissible lists. Along a sequence of lists
> of Theorem A, `R/Phi -> 1` if and only if `r/N -> 0`.

> **Corollary D.** For `1 <= a <= D` and `a < j <= N - 1`, the mean number of `a`-factors of a uniform `j`-regular graph
> is `(1 + o(1)) B(j,a)`, `B(j,a) = c W(j)/(W(a) W(j-a))`; and both `R ~ Phi` and the formula of Theorem A hold for the
> lists `(a, j-a, N-1-j)`.

- Article: Emma Vine, *Factorizations of the complete graph with at most two factors of unbounded degree*
  ([`../article/bounded-degree-factorizations.pdf`](../article/bounded-degree-factorizations.pdf)).
  DOI: [doi:10.5281/zenodo.25636158](https://doi.org/10.5281/zenodo.25636158) (version 2).

No rate of convergence and no explicit threshold is stated. A formal proof of a theorem does not certify the text of the
article, which has to be read on its own. The work has not been reviewed by an independent human expert.

## What is verified, and what is not

| Statement of the article | In Lean |
|---|---|
| Theorem A | verified (`MixedDegree.theoremMain`) |
| Corollary B | verified (`BoundedDegree.theoremA`) |
| Corollary C, both statements | verified (`MixedDegree.corollaryC_main`, `corollaryC_main_sharp`) |
| Corollary D, both statements | verified (`BoundedDegree.corollaryDMean`, `corollaryDCount`) |
| local estimate (Theorem 3.2) | proved in Lean (`localEstimate`); its statement is in `BoundedDegree/Hypotheses.lean`, not in `Challenge.lean` |
| numerical tables of the article | **not verified** |
| the remark on the ratio for a proportion `x` of perfect matchings (`F(N,k)`), and the other remarks of the introduction | **not verified** |

The formal proof does not follow the text of the article everywhere:

| Article | In Lean |
|---|---|
| Section 7: tree and forest formulas, Cayley's formula | an interpolation induction and a majorant induction on clusters |
| Section 7: complex covariance, completion of the square | an explicit real realisation; diagonalisation of a symmetric matrix; a truncated Neumann series |
| Section 6: patterns and long paths | expansion of the indicators around a constant; random colouring of paths into classes |
| Section 9: the two zones, far region | no Cauchy formula: the interpolation constant is absorbed by moving the point; cruder bounds at the few modified sites |
| Lemmas IX.2, IX.3 | a recursion by one integration by parts; integration of one variable at a time |
| small-pattern family | one labelled copy per labelling, which changes `Dev` by a bounded factor |
| Section 3, upper bound: blocks of colours fixed in advance | the family of sets of colours is defined first, and the blocks are chosen after the set |

In `TheoremMain` condition (ii) is written with a set of at most one colour (equivalent to leaving out the largest
degree), and in `TheoremMain` and `Covered` the bound `2 N^(1/150)` is written `N^(1/150) + N^(1/150)`, so that the definition compiled with the
proofs is literally that of `Challenge.lean`.

This table comes from the notes made during the formalization, not from a line by line comparison. The formal proofs of
intermediate lemmas do not certify the corresponding lemmas of the article in their written form.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its seven `sorry` are intentional: they are
the statements to be proved (`MixedDegree.theoremMain`, `corollaryC_main`, `corollaryC_main_sharp`, then
`BoundedDegree.theoremA`, `corollaryDMean`, `corollaryDCount`, `theoremB`; the last is a special case of Theorem A, the
second theorem of the first version of the article). The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

Tests of the definitions, checked by the kernel: `R(1,1,1) = 6` and `R(1,2) = 3` on `K_4`, `R(2,2) = 12` and `R(4) = 1`
on `K_5` (`BoundedDegree/SmallCases.lean`).

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

The build takes about 45 minutes with two parallel jobs, once Mathlib is downloaded.

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`.

A stronger check submits the compiled code to the kernel once more, with the program `leanchecker` that comes with Lean,
one module at a time:

```bash
bash scripts/kernel_check.sh                              # all modules, one after the other
bash scripts/kernel_check.sh BoundedDegree.Main           # one module
```

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `BoundedDegree/Statement.lean`, `Main.lean` | definitions and statements; the theorems |
| `BoundedDegree/Lower.lean`, `Upper.lean`, `Skeleton.lean` | the reduction (section 3 of the article) |
| `BoundedDegree/Small/`, `Count/` | lists of factors of small degree, regular graphs (section 4) |
| `BoundedDegree/Blocks/` | second moment of a block (section 5) |
| `BoundedDegree/Local/` | the local estimate (sections 6 to 9) |
| `BoundedDegree/LargeColours/`, `Corollaries/` | the lists with at most two large degrees; Corollary D |
| `MixedDegree/` | Theorem A (`Main.lean`) and Corollary C (`CorollaryC.lean`): second moment with mixed degrees, upper and lower bounds |
| `OneFactorizations/` | unmodified copies of files of the library for the complete graph (see [`NOTICE`](NOTICE)) |

Section and lemma numbers in comments, and the names `theoremA` and `theoremB`, follow the first version of the article
or its drafts; the table above gives the correspondence.

## Use of AI tools

This work relies heavily on AI systems. The first notes on which the proof is based were produced with Astra 6.3. The
formalization was done with Claude (Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code). The author
directed the work.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
