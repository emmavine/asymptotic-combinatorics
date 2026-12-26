# Factorizations of the complete graph into many small and a few large regular factors

This folder contains formal proofs, in Lean 4 with Mathlib, of an asymptotic formula for the number `R(d)` of partitions
of the edges of the complete graph `K_N` into numbered spanning subgraphs `G_1, ..., G_r`, where `G_i` is `d_i`-regular
and the vertices are labelled. The list `d` is *admissible* when the `d_i` are positive, `d_1 + ... + d_r = N - 1` and
every `N d_i` is even. Let `W(s) = (s!/s^(s/2))^N`, `c = sqrt(2) e^(1/4)`, `u(s) = -1/4 + 1/(12 s)` and
`Phi(d) = c^(r-1) W(N-1) / (W(d_1) ... W(d_r))`. Let `w : N -> [1, infinity)` with `w(N) = o(log N)`; a degree is *large*
if it is at least `N/w(N)`.

> **Theorem A.** For every fixed `D` and every such `w`, uniformly over the admissible lists that satisfy (a) every degree
> is at most `D` or large, or (b) at most two degrees are large and the degrees in `(D, N/w(N))` add up to at most
> `N^(1/100)/2`:
> `R(d) = Phi(d) exp( (u(d_1) + ... + u(d_r))/N + o(1) )`.

> **Corollary B.** Among these lists, those with `r = o(N)` satisfy `R(d) = (1 + o(1)) Phi(d)`, as conjectured by
> Hasheminezhad and McKay (Conjecture 1.2 of arXiv:2206.12792) for all admissible lists.

> **Theorem P** (the form of Theorem C which is verified). Uniformly over the `s`-regular graphs `H` on `N` vertices whose
> adjacency matrix has norm at most `sqrt(N) log N` on the vectors of zero sum, and over `d` with `N d` even and
> `d, s - d` large, the number `Z_d(H)` of `d`-factors satisfies `|Z_d(H)/B(s,d) - 1| <= e/w(N)` for every `e > 0` and
> `N` large, and also `<= N^(-1/10)` for `N` large; `B(s,d) = c W(s)/(W(d) W(s-d))`.

- Article: Emma Vine, *Factorizations of the complete graph into many small and a few large regular factors*
  ([`../article/few-large-degrees.pdf`](../article/few-large-degrees.pdf)). DOI: [doi:10.5281/zenodo.25650707](https://doi.org/10.5281/zenodo.25650707).

The structure of the proof goes back to Mira, *Counting and exact uniform generation of labeled Latin squares*,
preprint [hexagon:2612.02237v1](https://hexagonmath.org/pdf/2612.02237v1), 14 December 2026, through the two earlier
articles of this repository.

No explicit threshold is stated. A formal proof of a theorem does not certify the text of the article, which has to be
read on its own. The work has not been reviewed by an independent human expert.

## What is verified, and what is not

| Statement of the article | In Lean |
|---|---|
| Theorem A | verified (`LargeDegrees.theoremA`) |
| Corollary B | verified (`LargeDegrees.corollaryB`) |
| Theorem C (norm at most `2 N^(3/4)`, `abs(log X) <= 2 N^(-1/6)`) | **not verified**; only the weaker `theoremP` and `theoremPRate` |
| the weaker form of Theorem C used for Theorem A | verified (`theoremP`, `theoremPRate`, `importedFactorCount`) |
| Lemma 3.1 and 3.2 (bounds from the spectral gap) | proved in `LargeDegrees/Spectral/Main.lean`; not in `Challenge.lean` |
| spectral estimate for random regular graphs | formalized with the threshold `sqrt(N) log N` only |
| the examples and remarks of the introduction, the table of regimes | **not verified** |

The formal proof differs from the written one:

| Article | In Lean |
|---|---|
| Theorem C | the weaker form above |
| Section 4: Gaussian tail for the probability of leaving the box | Markov's inequality; other explicit constants |
| Sections 7 and 8: removal chains with maximal couplings | sub-probabilities |

In `CondB` the bound `(sum) <= N^(1/100)/2` is written `sum + sum <= N^(1/100)`, so that the definition compiled with the
proofs is literally that of `Challenge.lean`. This table comes from the notes made during the formalization, not from a
line by line comparison.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its four `sorry` are intentional: they
are the statements to be proved (`theoremA`, `corollaryB`, `theoremP`, `theoremPRate`). The proofs, with the same names,
are reached through [`Solution.lean`](Solution.lean). [`comparator.json`](comparator.json) describes this pair for
Comparator. [`formalization.yaml`](formalization.yaml) records sources, authorship, use of AI and review status.

That the hypotheses can be satisfied is checked in `LargeDegrees/NonVacuity.lean`: `w = 3` is admissible as a function
`w`, and the complete graph satisfies the spectral hypothesis.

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
bash scripts/kernel_check.sh LargeDegrees.Final           # one module
```

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `LargeDegrees/Statement.lean` | definitions and statements |
| `LargeDegrees/Spectral/`, `Imported/`, `Box/`, `Generic/`, `Constants/` | the number of factors of a graph with a spectral gap |
| `LargeDegrees/Reduction/`, `Hosts.lean`, `Hypotheses.lean`, `Skeleton.lean` | random hosts and the reduction of Theorem A |
| `LargeDegrees/CaseA/`, `CaseB/`, `CaseBMany/` | the cases (a) and (b) |
| `LargeDegrees/Final.lean`, `CorollaryB.lean`, `FactorCount.lean` | the theorems |
| `BoundedDegree/`, `MixedDegree/`, `OneFactorizations/` | unmodified copies of files of earlier folders of this repository (see [`NOTICE`](NOTICE)) |

Section and lemma numbers in comments refer to the article or to its drafts and need not coincide with the article.

## Use of AI tools

This work relies heavily on AI systems. The results, including their main ideas, were found, the proofs were written and
checked, and the article was written with Claude (Anthropic; the models Opus 5.6, Opus 5.5 and Sonnet 5.6, used through
Claude Code). The author directed the work.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
