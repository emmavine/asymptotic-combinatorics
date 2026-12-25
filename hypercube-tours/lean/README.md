# Random link tours of the hypercube

This folder contains a formal proof, in Lean 4 with Mathlib, of the limit of the least cost of a tour of the hypercube
with independent random edge costs. It is the folder `hypercube-tours` of
<https://github.com/emmavine/asymptotic-combinatorics>.

The article is Emma Vine, *Random link tours of the hypercube*, version 2 ([doi:10.5281/zenodo.25636268](https://doi.org/10.5281/zenodo.25636268)), in the folder
`hypercube-tours/article` of the repository. Numbers of lemmas and sections below are those of version 2.

The edges of the hypercube `Q_n` get independent costs with a common law on `[0,∞)` whose distribution function `F`
satisfies `F(t)/t^s → 1` as `t → 0`, where `0 < s < ∞`. Let `T(Q_n)` be the least cost of a tour (Hamiltonian cycle).

> **Theorem** (Theorem 1 of the article).
>
> 1. If the costs have a finite `p`th moment, `1 ≤ p < ∞`, then `n^(1/s) 2^(-n) T(Q_n) → β_{2,s}` in `L^p`, where
>    `0 < β_{2,s}`. The same holds for the least cost of a 2-factor.
> 2. For exponential costs of mean one and for costs uniform on `[0,1]`, for every `ε > 0` there is `c > 0` such that
>    `P(|n 2^(-n) T(Q_n) - β_{2,1}| > ε) ≤ exp(-c 2^n / n)` for all large `n`.

The constant `β_{2,s}` is that of the random link travelling salesman problem on the complete graph. No hypothesis is
assumed.

## What is proved, and what is not

Proved in Lean: the theorem above, as stated in [`Challenge.lean`](Challenge.lean).

**Not** formalized, although it appears in the article:

- the corollary on the essential uniqueness of almost optimal tours and `2`-factors, and the limit law of their costs;
- the proposition of the section on regular graphs (the graphs in which the cheapest tour is more expensive);
- the numerical value `β_{2,1} = 2.0415…`;
- the intermediate lemmas of the article as they are written there.

## Differences with the article

The formal proof establishes the same theorem. Its arguments for Lemma 4.1 (Harris' inequality) and for the centres of
Lemma 5.1 (Hamming codes) are those of the article; others differ.

- **Lemma 5.2.** The Sauer–Shelah bound for the number of sign patterns is used.
- **Duality (Section 5).** Instead of linear programming duality, an optimal fractional solution is made integral by
  cancelling cycles, and the prices are potentials in the residual graph.
- **The local rule (Lemma 6.1).** The probability that a vertex of high degree is near a given edge is bounded by exploring
  paths, not through the local limit. The rule is also shown to depend only on the marks of the edges of the cube.
- **Few cycles (Lemma 7.2).** No change of measure: the lower bound comes directly from resampling.
- **Gaussian concentration** is proved by the argument of Maurey and Pisier, with the constant `2/π²`.
- Several estimates are normalised differently (contacts are counted level by level).

The lower bound and the description of the constant come from the formalization of the folder `random-tours` of the
repository.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib, and states
`HyperTours.hypercubeLimit` and `HyperTours.hypercubeConcentration`. Its two `sorry` are intentional: they are the
statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

Some conventions of Lean deserve attention.

- The vertices of `Q n` are the functions `Fin n → Bool`. A cost is given to every element of `Sym2`; only those of the
  edges of the cube enter the cost of a tour.
- The least cost over an empty family is `0`. For the tours this happens only for `n < 2`, which does not matter for the
  limit.
- A 2-factor is a set of edges of the cube in which every vertex has degree 2.
- The `L^p` norm of Mathlib (`eLpNorm`) is `∞` for a function which is not measurable, so the statements contain
  measurability.
- The integrals of Mathlib are `0` for functions which are not integrable. A solution of the equation is required to have
  finite `A(x)`, and `0 < β_{2,s}` shows that the integral defining the constant is not such a default value.
- The theorem `HyperTours.two_atLeastTwo` only gives a name to the proof behind the numeral `2`, so that the definitions of
  `Challenge.lean` and of the proof are the same terms.

Other checks of the definitions, proved in Lean in [`Audit/Sanity.lean`](Audit/Sanity.lean):

- `card_of_isTour`, `tourCost_one`: a tour has `2^n` edges, and with all costs equal to one the least cost is `2^n`
  (`n ≥ 2`);
- `hypotheses_satisfiable`: for every `p`, a law of costs of pseudo-dimension one and a solution of the equation exist
  which satisfy the hypotheses of the convergence theorem.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statement and the axioms
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`. The expected axioms are the three
standard ones: `propext`, `Classical.choice`, `Quot.sound`. The script also checks that every definition and statement of
`Challenge.lean` is the same in the proved version (`scripts/CompareStatement.lean`). Comparator does this independently.

### Second check by the kernel

`#print axioms` does not reveal a declaration that was added without being examined by the kernel. `check.sh` searches the
sources for the option that allows this. A stronger check submits the compiled code to the kernel once more, with the
program `leanchecker` that comes with Lean, one module at a time:

```bash
bash scripts/kernel_check.sh                        # all modules, one after the other
bash scripts/kernel_check.sh HyperTours.Final       # one module
```

Do not run `leanchecker HyperTours`: it checks all modules at the same time, which can exhaust the memory. Mathlib is
taken as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `HyperTours/Statement.lean`, `Final.lean` | the same definitions, used by the proof; Theorem 1 |
| `HyperTours/Named.lean`, `Layers.lean`, `Skeleton.lean` | the main intermediate statements, and how they give Theorem 1 |
| `HyperTours/Basic.lean`, `Lower.lean`, `Assembly.lean` | the cube, the lower bound, Section 9 |
| `HyperTours/Prob/` | Sections 4, 5 and 6: short cycles, prices, local rule, completion |
| `HyperTours/Layer/` | Lemma 6.3 |
| `HyperTours/Join/` | Sections 7, 8, 9: contacts, switches, joining into a tour, concentration |
| `Audit/Sanity.lean` | checks of the definitions |
| `Tours/` | the part of the formalization of `random-tours` which is used (see [`NOTICE`](NOTICE)) |

## Origin of the code

The files were written for this project, on top of Mathlib and of the modules of the folder `random-tours` of the
repository. A few lemmas are adapted from the folder `random-assignment` (see [`NOTICE`](NOTICE)). No code from a third
party is included.

## Use of AI tools

This work relies heavily on AI systems. The original manuscript of the article was prepared with Astra (versions 6.2 and
6.3). Claude (Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code) was then used to prepare the
article and to write the formal proof. The author, Emma Vine, directed the work. No human expert has reviewed it. The
statements above have been checked by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
