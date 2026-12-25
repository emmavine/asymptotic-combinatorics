# Gray codes for independent sets in graphs of bounded degree

This folder contains formal proofs, in Lean 4 with Mathlib, about a natural parity condition for listing the
independent sets of a graph one vertex at a time: the condition is necessary; it is not sufficient at maximum degree 38;
it is sufficient for several classes of large graphs. It is the folder `independent-sets-gray` of
<https://github.com/emmavine/asymptotic-combinatorics>.

The article is Emma Vine, *Gray codes for independent sets in graphs of bounded degree*, in the folder
`independent-sets-gray/article` of the repository. DOI: [10.5281/zenodo.25617182](https://doi.org/10.5281/zenodo.25617182).

For a finite graph `H`, let `I(H)` be the graph whose vertices are the independent sets of `H`, two of them being adjacent
when they differ by exactly one vertex, and let `s(H) = I(H; -1)` be the number of independent sets of even size minus the
number of those of odd size. A Hamiltonian cycle of `I(H)` forces `s(H) = 0`, and a Hamiltonian path forces `|s(H)| <= 1`.

In the *parity criterion* for a graph `H`, both converses hold: `I(H)` has a Hamiltonian cycle if and only if `s(H) = 0`,
and a Hamiltonian path if and only if `|s(H)| <= 1`.

## Results

Stated in [`Challenge.lean`](Challenge.lean), proved in Lean, using only the three standard axioms.

**The parity condition is not sufficient** (namespace `IndepGray`):

- `path_necessary`, `cycle_necessary`: the parity condition is necessary (this is known);
- `mainStatement`: there is `m0` such that for every `m >= m0` there is a connected graph `H` on `59 m + 5` vertices, of
  maximum degree at most 38, with `s(H) = 0`, such that `I(H)` has neither a Hamiltonian cycle nor a Hamiltonian path;
- `criterionFails`: for every `N` there is a graph with at least `N` vertices and maximum degree at most 38 for which both
  converse implications fail.

**The parity criterion holds** (namespace `IndepPos`):

The names refer to Theorems B and C of the article.

- `degree_seven` (B (i)): for all large graphs of maximum degree at most 7;
- `bipartiteStatement` (B (ii)): for every `Δ`, for all large bipartite graphs of maximum degree at most `Δ`;
- `matchingStatement` (B (iii)): for every `Δ`, for the matchings (independent sets of the line graph) of all graphs of maximum degree
  at most `Δ` with sufficiently many edges;
- `degree_four`: the special case of B (i) with maximum degree at most 4, with a shorter proof;
- `pairStatement` (Theorem C): for all large graphs of maximum degree at most `Δ` with a set `R` of at least `α n` vertices, inducing
  a graph of maximum degree at most 1, such that the independent sets avoiding `R` satisfy a Poincaré inequality with
  constant `n^B`.

None of the thresholds is explicit.

## Not formalized, although it appears in the article

- Theorem A as stated there, with its graph on `59 m - 4` vertices: Lean proves a variant (see below);
- the statement about matchings in Theorem A: that every matching of `I(H)` leaves many vertices uncovered, so that `I(H)`
  has no perfect matching;
- the explicit threshold `m >= 300000` of Theorem A;
- the explicit graph with 114 vertices (Proposition 3.3);
- the families of exceptions of small size described in the introduction, hence the lower bound 34 for the threshold at
  maximum degree 7;
- Remark 10.6 (claw-free graphs) and the last subsection of Section 10;
- the theorem of Chen, Liu and Vigoda, which neither the article nor the formal proof needs.

## Differences with the article

### Positive results

The statements of Theorems B and C are those of the article, without hypothesis. The inequality (1.2) of Theorem C is `PartGap` with the constant `n^B`. The formal proofs
follow the plan of Sections 6 to 10 of the article, but not every argument; for instance the last step (putting the omitted
independent sets back) is organised differently when `R` is independent.

For Theorem B (i) neither the article nor the Lean proof uses the theorem of Chen, Liu and Vigoda. The Poincaré inequality needed, on the
independent sets of graphs of maximum degree at most 5 with the uniform measure, is proved in `IndepPos/Five/`: a bound
on the total influence of a vertex, by a recursion on the number of vertices, then an induction which turns this bound into
the inequality with a polynomial constant. The exponent obtained is very large and no attempt was made to optimise it.

### Negative results

The graph of the formal proof is a variant of the graph of Theorem A of the article.

| | Article | Lean |
|---|---|---|
| number of vertices | `59 m - 4` | `59 m + 5` |
| rank | every `m >= 300000` | every `m >= m0`, with `m0` not explicit |
| groups of type A | the group 0 is smaller | all have the same size |
| change of sign | two vertices added to the group 0 | a separate graph on five vertices: a path `v w t1` and a triangle `t1 t2 t3`; `v` is joined to the right side of the group 0 |
| the last bijection | uses the group 0 as it is | the right side of the group 0 has no edge from it |
| arrows between the groups of type A | a random cyclic permutation | the fixed cycle `i -> i+1` |
| signed sum over the family used | `4^(6m-1)` in absolute value | `4^(6m)` |
| balanced independent sets | fewer than a tenth of that number | fewer than `4^(6m)` |
| conclusion | no perfect matching, hence no Hamiltonian path or cycle | no Hamiltonian path or cycle |

Both proofs choose the graph at random and use a first moment. In the Lean proof the multinomial coefficients and the number
of cyclic permutations are replaced by product weights and a transfer matrix. The rational certificate for the exponent is
the one of the article (the bound `9993/10000`).

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its `sorry` are intentional: they are
the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator.
[`formalization.yaml`](formalization.yaml) records sources, authorship, use of AI and review status.

Some conventions of Lean deserve attention.

- The independent sets include the empty set.
- A Hamiltonian cycle is a cycle in the sense of graph theory, so it has at least three vertices. When `H` has one vertex,
  `I(H)` is an edge: `s(H) = 0` and there is no cycle, so the criterion for cycles fails for this graph.
- When `H` has no vertex, `I(H)` is a single vertex: it has a Hamiltonian path (of length zero) and no cycle, and
  `s(H) = 1`.

Checks of the definitions, proved in Lean in [`Audit/Sanity.lean`](Audit/Sanity.lean): the independence polynomial and the
two criteria on graphs with at most three vertices, the two degenerate cases above, and the main theorem (for paths) written
out with the notions of Mathlib only. In [`Audit/Positive.lean`](Audit/Positive.lean): the positive statements applied to two
infinite families, one with a Hamiltonian cycle and one with a path but no cycle, so that they are not vacuous; independent
sets of a line graph are matchings.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

The build takes about one hour on a desktop computer, Mathlib being downloaded already compiled. Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statement and the axioms
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`. The expected axioms are the three
standard ones: `propext`, `Classical.choice`, `Quot.sound`. The script also checks that every definition and statement of
`Challenge.lean` is the same in the proved version (`scripts/CompareStatement.lean`).

### Second check by the kernel

`#print axioms` does not reveal a declaration that was added without being examined by the kernel. `check.sh` searches the
sources for the option that allows this. A stronger check submits the compiled code to the kernel once more, with the
program `leanchecker` that comes with Lean:

```bash
bash scripts/kernel_check.sh                                   # all modules, one after the other
bash scripts/kernel_check.sh IndepGray.Counterexample.Main     # one module
```

This takes about an hour and a half. Do not run `leanchecker IndepGray`: it checks all modules at the same time, which can exhaust
the memory. Mathlib is taken as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `IndepGray/Statement.lean`, `IndepPos/Statement.lean` | the same definitions, used by the proofs |
| `IndepGray/Parity.lean` | the parity condition is necessary; the signed obstruction to a Hamiltonian path |
| `IndepGray/Counterexample/` | the counterexample of maximum degree 38 |
| `IndepPos/Basic.lean` to `Main.lean`, `Bipartite.lean` | the positive results when `R` is independent; bipartite graphs |
| `IndepPos/Narrow.lean`, `Matchings.lean` | the spectral gap without hypothesis; matchings |
| `IndepPos/Five/`, `Transport.lean` | the spectral gap for maximum degree 5; degrees 6 and 7 |
| `IndepPos/Pair/` | the general form (`R` of maximum degree at most 1); degree 4 |
| `ArcMarginals/` | the modules of the realization theorem (random Hamiltonian circuits with prescribed arc marginals), from `arc-marginals/lean`; article: Emma Vine, *Prescribing the arc marginals of a random Hamilton cycle*, doi:10.5281/zenodo.25555561 |
| `Ruskey/` | tools for symmetric matrices, from `ruskey-linear-extensions/lean` |
| `Audit/` | checks of the definitions |

## Origin of the code

`IndepGray/`, `IndepPos/` and `Audit/` were written for this project, on top of Mathlib. `ArcMarginals/` and `Ruskey/` are
copies of modules of two other folders of the same repository. `ArcMarginals/VdW/` is ported, with modifications, from
`formalization-beyond-bethe` by Nima Anari (Apache-2.0). Details are in [`NOTICE`](NOTICE).

## Use of AI tools

This work relies heavily on AI systems. The original ideas come in part from Astra 6.3. The library of the realization
theorem (`ArcMarginals/`) was prepared with Astra (versions 6.2 and 6.3) and with Claude. The rest of the formalization in
Lean was carried out with Claude Opus 5.6 and Claude Sonnet 5.6 (Anthropic), used through Claude Code. The author, Emma
Vine, directed the work. No human expert has reviewed it. The statements above have been checked by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The files of `ArcMarginals/VdW/` keep their
copyright notice; see [`NOTICE`](NOTICE).
