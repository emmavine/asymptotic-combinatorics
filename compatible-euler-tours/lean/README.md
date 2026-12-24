# Pairwise compatible Euler tours up to an additive constant

This folder contains a formal proof, in Lean 4 with Mathlib, of the main theorems of the article by Emma Vine, *Pairwise compatible
Euler tours up to an additive constant* ([doi:10.5281/zenodo.25580117](https://doi.org/10.5281/zenodo.25580117)). It is the folder `compatible-euler-tours/lean` of
<https://github.com/emmavine/asymptotic-combinatorics>; the article is in `compatible-euler-tours/article`.

An Euler tour of a graph is a closed walk that uses every edge exactly once. A *transition* is a pair of edge-ends which follow each
other in a tour, at the same vertex. Two Euler tours are *compatible* if they have no transition in common. A graph of minimum degree
`δ` never has more than `δ − 1` pairwise compatible Euler tours.

> **Theorem.** There is an absolute constant `C` with the following properties.
>
> 1. Every connected graph with even degrees, all at least `δ`, has at least `δ − C` pairwise compatible Euler tours.
> 2. Every connected digraph whose in-degrees and out-degrees are equal, and at least `δ`, has at least `δ − C` pairwise compatible
>    Euler tours.
> 3. For every `b` there is a constant `C_b` such that, in both cases, `δ − C_b` such tours can be constructed one after the other, where
>    the `i`-th tour also avoids an `i`-th list of forbidden transitions. Every edge-end occurs at most `b` times in a list, and the
>    `i`-th list is only revealed after the first `i − 1` tours have been constructed.

Graphs are finite; loops and parallel edges are allowed. Nothing is assumed about the number of vertices or the maximum degree. No
hypothesis is assumed.

**What this does not say.** The constants are not explicit, and those of the written proof are enormous. For `δ ≤ C` the theorem is
empty. **Jackson's conjecture** (1987), which asks for `2k − 2` tours if all degrees are at least `2k`, **is not proved here**, and to
our knowledge it remains open. It is stated for comparison in [`Jackson/Conjecture.lean`](Jackson/Conjecture.lean), as a definition
which no other file uses. The library is called `Jackson` after the author of the conjecture.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib, and states four theorems.

| Name | Statement | Article |
|---|---|---|
| `Jackson.undirectedTheorem` | `UndirectedTheorem` | Theorem 1 |
| `Jackson.directedTheorem` | `DirectedTheorem` | Theorem 2 |
| `Jackson.undirectedOnline` | `UndirectedOnline` | Theorem 3 (i), graphs |
| `Jackson.directedOnline` | `DirectedOnline` | Theorem 3 (i), digraphs |

Its four `sorry` are intentional: they are the statements to be proved. The proofs, with the same names, are reached through
[`Solution.lean`](Solution.lean). [`comparator.json`](comparator.json) describes this pair for
[Comparator](https://github.com/leanprover/comparator). [`formalization.yaml`](formalization.yaml) records sources, authorship,
use of AI and review status.

Some conventions deserve attention.

- A graph is given by the two ends of each edge. The degree counts edge-ends, so a loop counts twice.
- A tour is a cyclic sequence indexed by the integers modulo the number of edges. Its transitions do not change if the tour is rotated
  or reversed, and a tour is not compatible with itself. So pairwise compatible tours are different also up to rotation and reversal.
- A transition is a pair of edge-*ends*. In a simple graph this is the same as a pair of consecutive edges. With parallel edges or
  loops, two edges can follow each other in several ways, and these are different transitions.
- `δ` is any lower bound for the degrees, for instance the minimum degree, and `δ − C` is `0` if `δ ≤ C`.
- In `Online`, the list of each round comes after the previous tours in the order of the quantifiers. So it may depend on them.
- Vertices and edges form types in `Type`. This is no restriction for finite graphs.

Tests of the definitions, proved in [`Jackson/Tests.lean`](Jackson/Tests.lean):

- `transition_injective`, `reverse_transitions`, `not_compatible_self`: a tour never repeats a transition, reversing it changes nothing,
  and it is not compatible with itself.
- `even_degree`, `twoLoops_no_tour`: a graph with a tour has even degrees; even degrees without connectedness are not enough.
- `upper_bound`: there are at most `δ − 1` pairwise compatible tours.
- `compatible_iff_edges`: in a simple graph, tours are compatible if and only if no two edges are consecutive in both.
- `Online.lists`, `triangle_not_online`: the version with lists contains the one where all lists are known in advance, and lists are a
  real restriction.
- `complete_tours`, `loops_diTours`: the hypotheses can be satisfied for every `δ`. For every `m` the theorems give `m` pairwise
  compatible tours of some complete graph, and of some digraph with one vertex.

## What is proved, and what is not

Proved in Lean: the theorem above, exactly as stated in `Challenge.lean`.

**Not** formalized, although it appears in the article:

- Theorem 3 (ii), the asymptotic number of sequences of compatible tours;
- Corollaries 1.1 and 1.2, on Hamilton cycles in line graphs and on de Bruijn sequences;
- the example which shows that `δ − 1` tours are not always possible.

The article follows the formal proof, in the same order. Some details differ, for instance several numerical constants and the choice of
the reserved edges; its section on the formal verification lists the differences and gives a table of the corresponding statements.
The realization theorem, which both proofs use, is not assumed here: its proof is included in `ArcMarginals/`.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

The build takes about 40 minutes with four threads. On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`. The expected axioms are the three
standard ones: `propext`, `Classical.choice`, `Quot.sound`. The script also checks that every definition and statement of
`Challenge.lean` is the same in the proved version (`scripts/CompareStatement.lean`). Comparator does this independently.

### Second check by the kernel

`#print axioms` does not reveal a declaration that was added without being examined by the kernel. `check.sh` searches the
sources for the option that allows this. A stronger check submits the compiled code to the kernel once more, with the
program `leanchecker` that comes with Lean. The 209 modules of this folder which contain declarations have been accepted by it, one
module per run (about two hours in all).

```bash
bash scripts/kernel_check.sh                  # all modules, one after the other
bash scripts/kernel_check.sh Jackson.Step     # one module
```

Do not run `leanchecker Jackson`: it checks all modules at the same time, which can exhaust the memory. Mathlib is taken as
compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Jackson/Statement.lean` | the same definitions and statements, used by the proof |
| `Jackson/Splice.lean`, `Game.lean`, `Tours.lean` | the game at one vertex, and the reduction of the theorems to it |
| `Jackson/Expander.lean`, `Sampling.lean`, `Law.lean`, `PairLaw.lean`, `OrdLaw.lean` | a random reply in the game, from the realization theorem |
| `Jackson/Potential.lean`, `OneStep.lean`, `Step.lean` | a potential for symmetric matrices; one round of the first phase |
| `Jackson/Link.lean`, `LinkAll.lean`, `AddMany.lean`, `Round.lean`, `Finish.lean`, `State.lean`, `Phase.lean`, `Bundles.lean`, `Scales.lean`, `Blocks.lean`, `Stage.lean`, `Reserves.lean` | blocks, reserved edges, and the passage from one scale to the next |
| `Jackson/PhaseOrd.lean`, `OrdGame.lean`, `OrdMain.lean`, `Undirected.lean` | the game on complete graphs; the theorems on graphs |
| `Jackson/Flow.lean`, `NearBal.lean`, `BipRound.lean`, `PhaseBip.lean`, `BipRes.lean`, `BipNum.lean`, `BipMain.lean`, `Directed.lean` | the game on complete bipartite graphs; the theorems on digraphs |
| `Jackson/Tests.lean` | tests of the definitions |
| `Jackson/Conjecture.lean` | Jackson's conjecture, an open statement, not proved |
| `ArcMarginals/` | the realization theorem for doubly stochastic matrices |

## Origin of the code

- `ArcMarginals/` and `ArcMarginals.lean` are an **unmodified copy** of the library in `arc-marginals/lean` of this repository, which
  accompanies *Prescribing the arc marginals of a random Hamilton cycle*
  ([doi:10.5281/zenodo.25555561](https://doi.org/10.5281/zenodo.25555561)). With the copy, this folder can be checked alone. In a
  clone of the repository, `diff -r ArcMarginals ../../arc-marginals/lean/ArcMarginals` shows no difference.
- `ArcMarginals/VdW/` is **not original**. It is ported, with modifications, from
  [`nimaanari/formalization-beyond-bethe`](https://github.com/nimaanari/formalization-beyond-bethe) (commit `325cda6`,
  copyright (c) 2026 Nima Anari, Apache License 2.0). See [`NOTICE`](NOTICE).
- The files of `Jackson/` were written for this project, on top of Mathlib.

## Use of AI tools

This work relies heavily on AI systems. The original manuscript of the article was prepared with Astra (versions 6.2 and 6.3). Claude
(Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code) was used for the present text and for the Lean
formalization, including the search for a proof suited to Lean. The library `ArcMarginals` was prepared with Claude and with Astra
(versions 6.2 and 6.3). The author directed the work. No human expert has reviewed it. The statements above have been checked by the
Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The files of `ArcMarginals/VdW/` keep
the copyright of their original author; see [`NOTICE`](NOTICE).
