# Random Hamiltonian circuits with prescribed arc marginals

This project accompanies the article by Emma Vine, *Prescribing the arc marginals of a random Hamilton cycle*
([`../article/arc-marginals.pdf`](../article/arc-marginals.pdf), [doi:10.5281/zenodo.25555561](https://doi.org/10.5281/zenodo.25555561)).

This folder contains a formal proof, in Lean 4 with Mathlib, of a realization theorem for doubly stochastic matrices
and of applications of it, and of two results for matrices with several blocks.

> **Theorem.** Let `W` be a doubly stochastic matrix with zero diagonal satisfying the hypotheses below, at a large enough
> rank `n`. Then there is a random permutation with a single cycle (an oriented Hamiltonian circuit) which only uses arcs
> `x → y` with `W x y ≠ 0`, and which uses the arc `x → y` with probability **exactly** `W x y`.

## What it means

`W` can be seen as a fractional Hamiltonian circuit: every row and every column has total weight one. The theorem says
that, under expansion and dispersion hypotheses, such a fractional object is an average of genuine circuits.

A second theorem (Theorem 16.1 of the article, `Blocks.block_theorem`) allows the rows and columns of `W` to be grouped
into any number of blocks, each with the spectral gap and norm hypotheses below, under the condition that there is no
*direct arc*, that is, no arc between two vertices whose in-arcs and out-arcs lie in different blocks.

The criterion for direct arcs (Theorem 16.4 of the article, `Blocks.Direct.direct_theorem`) allows direct arcs when
each block is non-empty and has at most `n ^ a'` vertices entering it from another block, with `a' < a`. Then `W` is the
matrix of arc marginals of a random Hamiltonian circuit if and only if there is a random *imposable* set of direct arcs
(one that a circuit can use exactly) which contains each direct arc with probability its weight
(`Blocks.Direct.DirectCondition`); in that case the circuit law can be chosen with the entropy lower bound. Connectivity
of the blocks is not assumed. The corollaries of this criterion given in the article are not formalized.

## Hypotheses

The parameters are `0 < a < 1`, `B ≥ 1`, `D ≥ 1` and a function `nn : ℕ → ℕ`. The matrix is *admissible at rank `n`* if:

1. it is doubly stochastic with zero diagonal, on at most `exp (n ^ D)` points;
2. the points split into `r ≤ n ^ D` cyclic classes of equal size, and `W x y ≠ 0` only from one class to the next;
3. every block between two consecutive classes has spectral gap at least `n ^ (-B)`;
4. every non-zero entry is at least `n ^ (-D)`;
5. for every `C` with `nn C ≤ n`, every submatrix with at most `n ^ C` rows and columns has operator norm at most
   `n ^ (-a)`.

The threshold `n₀` depends on `a, B, D` and `nn`. The rank `n` is a parameter of the hypotheses; it is not the number of
points. `Audit/Equivalence.lean` proves that the hypotheses hold for the walk on the hypercube `Q_n`, for every `n ≥ 2`.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. The same definitions are written out in
[`Audit/Statement.lean`](Audit/Statement.lean).

| Statement | Content |
|---|---|
| `Statement.Theorem` | the realization theorem, with exact arc marginals |
| `Statement.CountingTheorem` | at least `exp (-∑ W log W - N - o(N))` circuits in the support, `N` the number of points |
| `Statement.HypercubeCorollary` | a random Hamiltonian cycle of `Q_n` using every oriented edge with probability `1/n` |
| `Statement.CubeLowerBound` | `Q_n` has at least `((1 - ε) n / e) ^ (2 ^ n)` Hamiltonian cycles for large `n` |
| `Statement.ProductCriterion` | which products of many small connected graphs are Hamiltonian |
| `Statement.DirectedProductCriterion` | the same for strongly connected digraphs, in terms of periods |
| `Statement.BlockTheorem` | exact arc marginals for matrices with any number of blocks and no direct arc (hypotheses: `Statement.BlockSystem`) |
| `Statement.DirectTheorem` | with direct arcs: exact arc marginals exist if and only if `Statement.DirectCondition` (hypotheses: `Statement.DirectSystem`) |

`Audit/Equivalence.lean` proves all of them, as `Statement.theorem_holds`, `Statement.countingTheorem`,
`Statement.hypercubeCorollary_holds`, `Statement.cubeLowerBound`, `Statement.productCriterion`,
`Statement.directedProductCriterion`, `Statement.blockTheorem_holds` and `Statement.directTheorem_holds`. `Audit/SmallCases.lean` proves `H 2 = 1` and `H 3 = 6` as tests of the
definition of the number of cycles, and `Audit/ProductExamples.lean` applies the product criterion to examples.

The stronger form `Realization.RealizationTheorem` (in `ArcMarginals/Realization/Statement.lean`) gives in addition a
lower bound on the entropy of the law, a bound on the energy of every circuit and a bound on the probability of two arcs.
`Blocks.BlockTheorem` (in `ArcMarginals/Blocks/Statement.lean`) does the same for the theorem on blocks.
`ArcMarginals/Blocks/Examples.lean` tests it: one block, two copies exchanging one vertex, and non-vacuity.
`Blocks.Direct.DirectTheorem` (in `ArcMarginals/Blocks/Direct/Statement.lean`) adds the entropy bound to the criterion;
`ArcMarginals/Blocks/Direct/Example.lean` shows that its hypotheses and condition hold for a matrix with a direct arc.

## Palomar registry files

[`Challenge.lean`](Challenge.lean) states the eight statements with Mathlib only; [`Solution.lean`](Solution.lean) gives the
proofs under the same names. [`comparator.json`](comparator.json) lists the compared declarations for
[Comparator](https://github.com/leanprover/comparator), and [`formalization.yaml`](formalization.yaml) records sources,
authorship, use of AI and review status. The eight `sorry` in `Challenge.lean` are intentional: they are the statements to
be proved.

## What is proved, and what is not

- The statements above are proved without further hypotheses.
- They are asymptotic: no explicit value of the thresholds is given, and nothing is said below them.
- For products of graphs and digraphs only the **Hamiltonicity criterion** is formalized. A law with prescribed arc
  marginals on the Hamiltonian circuits of a product is **not** formalized.
- For the number of Hamiltonian cycles of the hypercube only the lower bound is formalized, not the upper bound; the
  hypercube statements concern the uniform weight only.
- That the hypothesis on direct arcs cannot simply be removed (Proposition 16.9 of the article) is **not** formalized.
- The work has not been reviewed by an independent expert.
- No claim of priority is made here for the applications.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the axioms and the statements
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`. The expected axioms are the three
standard ones: `propext`, `Classical.choice`, `Quot.sound`. The script does not compare the definitions of
`Challenge.lean` with those of `Audit/Statement.lean`; this is the role of Comparator.

### Second check by the kernel

`#print axioms` does not reveal a declaration that was added without being examined by the kernel. `check.sh` searches the
sources for the option that allows this. A stronger check submits the compiled code to the kernel once more, with the
program `leanchecker` that comes with Lean:

```bash
bash scripts/kernel_check.sh                                      # all modules, one after the other
bash scripts/kernel_check.sh ArcMarginals.Realization.Theorem     # one module
```

Do not run `leanchecker ArcMarginals`: it checks all modules at the same time, which can exhaust the memory. Mathlib is
taken as compiled.

## Contents

| Folder | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Audit/` | the same statements, their proofs from the library, tests |
| `ArcMarginals/Realization/` | the realization theorem (`Theorem.lean`) and its proof |
| `ArcMarginals/Blocks/` | matrices with several blocks: without direct arcs, and the criterion with them (`Direct/`) |
| `ArcMarginals/Applications/` | counting of circuits, the hypercube, products of graphs and digraphs |
| `ArcMarginals/Toolbox/` | general lemmas: walks, loop erasure, concentration, local lemma, flows |
| `ArcMarginals/Common/` | the hypercube, finite probability spaces, local lemma, edge isoperimetry |
| `ArcMarginals/VdW/`, `ArcMarginals/BetheBound.lean` | Gurvits's Bethe lower bound for the permanent |

## Origin of the code

- `ArcMarginals/VdW/` is **not original**. It is ported, with modifications, from
  [`nimaanari/formalization-beyond-bethe`](https://github.com/nimaanari/formalization-beyond-bethe) (commit `325cda6`,
  copyright (c) 2026 Nima Anari, Apache License 2.0). See [`NOTICE`](NOTICE).
- The other files were written for this project, on top of Mathlib. Classical results used in the proofs (the Lovász
  local lemma, McDiarmid's inequality, edge isoperimetry of the hypercube) are proved here or taken from Mathlib.

## Use of AI tools

This work relies heavily on AI systems: Claude (Anthropic; mainly the models Opus 5.6 and Sonnet 5.6, used through Claude Code) and Astra (versions 6.2
and 6.3), for the search for the proofs, the Lean formalization and the preparation of this repository. The results on
blocks were written and formalized with Claude Sonnet 5.6 and Opus 5.6. The author directed the work. The statements listed above have been checked by the Lean kernel.

## License

This repository is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The files of `ArcMarginals/VdW/` keep
the copyright of their original author; see [`NOTICE`](NOTICE).
