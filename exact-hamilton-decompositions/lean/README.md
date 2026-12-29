# Exact Hamilton decompositions of odd graphs, middle levels graphs and generalized Johnson graphs

Formal proofs, in Lean 4 with Mathlib, of the main theorems of the article below. No theorem has an unproved hypothesis. The
criterion of the article is covered only in part, as described here.

An *exact Hamilton decomposition* of a `d`-regular graph is a partition of its edges into `⌊d/2⌋` Hamilton cycles and, if `d`
is odd, one perfect matching. In the number `D(G)` of these partitions the vertices are labelled, and the cycles have neither
an order nor an orientation. `N` is the number of vertices.

| Article | Statement | In Lean |
|---|---|---|
| Theorem 1.2 | for large `k` the odd graph `O_k` and the middle levels graph `M_k` have an exact Hamilton decomposition | `Decomp.oddGraphTheorem_unconditional`, `Decomp.middleLevelsTheorem_unconditional` |
| Theorem 1.2 | for these graphs `log D = (N(k+1)/2)(log(k+1) - 2 + o(1))` | `Decomp.Count.oddGraphCounting`, `Decomp.Count.middleLevelsCounting` |
| Theorem 1.3 | for `v ≥ v₀` all generalized Johnson graphs `J(v,k,s)`, `1 ≤ s ≤ k ≤ v/2`, except `v = 2k = 2s`, and their bipartite double covers have an exact Hamilton decomposition, whatever the degree | `Decomp.johnsonTheorem_unconditional` |
| Theorem 1.3 | `log D = (Nd/2)(log d - 2 + o(1))` as `v → ∞` for all these graphs, uniformly in `k` and `s`, whatever the degree | `Decomp.CountLarge.johnsonCounting_all` |
| Theorem 4.3, **in part** | the criterion, existence and number, when `d ≤ ⌈log(2N)⌉^A`, for any fixed `A` | `Decomp.Pattern.criterion` |

The first row contains, for all sufficiently large `k`, the conjecture attributed to Biggs that `O_k` has `⌊(k+1)/2⌋` Hamilton cycles
without common edges.

Article: Emma Vine, *Exact Hamilton decompositions of odd graphs, middle levels graphs and generalized Johnson graphs*
([`../article/exact-hamilton-decompositions.pdf`](../article/exact-hamilton-decompositions.pdf)). DOI: [doi:10.5281/zenodo.25769140](https://doi.org/10.5281/zenodo.25769140).

A formal proof of a theorem does not certify the text of the article, which has to be read on its own. No human has
reviewed the proof.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its nine `sorry` are intentional: they are
the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

**Do the definitions mean what they should?** In Lean a Hamilton cycle is described by its graph: connected on all the vertices, with
two neighbours at each vertex. Two theorems compare this with Mathlib: `Decomp.Meaning.hasExactDecomposition_iff` says that a graph
has an exact decomposition if and only if it is `d`-regular and its set of edges has a partition into `⌊d/2⌋` Hamiltonian cycles
(`SimpleGraph.Walk.IsHamiltonianCycle`) and `d mod 2` perfect matchings (`SimpleGraph.Subgraph.IsPerfectMatching`), and
`Decomp.Meaning.numDec_eq_partitions` says that the number in the counting theorems is the number of these partitions.

Tests, in `Decomp/Tests.lean`, `Decomp/Examples.lean` and `Decomp/Count/Examples.lean`:

- `biggs`: for large `k`, `⌊(k+1)/2⌋` Hamiltonian cycles of the odd graph as walks of Mathlib, without common edges;
- `petersen`: the Petersen graph `O_2` has no exact decomposition, so a condition such as `k ≥ k₀` is necessary;
- `numDec_K4`, `numDec_K5`: the complete graphs with 4 and 5 vertices have 3 and 6 decompositions;
- `complete_graphs`, `kneser_fixed`: the theorem on Johnson graphs contains the complete graphs, and the Kneser graphs with `k` fixed;
- `excluded`: in the case `v = 2k = 2s` there is exactly one decomposition, and the estimate of the number is false;
- `hypotheses_satisfied`: infinitely many graphs satisfy the hypotheses of the criterion.

## What is not verified

- **The criterion for large degrees**, as it is stated in the article: Theorem 4.3 for degrees above a fixed power of `log N`, with its condition (G4)(b).
  The library contains a version with stronger hypotheses (`Decomp.CountLarge.largeHostCounting`, existence and number): the images
  of the places of the pattern are exactly uniform; each arc of the pattern is mapped to a given arc of the graph with probability at most `1/(Md)`, where `M` is
  the number of possible images of a place; and given the image of a place, each image of another place has probability at most `⌈log(2N)⌉^(-T)` with a
  large exponent `T`. It is sufficient for the Johnson graphs.
- **Random ordered decompositions**: the last part of Theorem 4.3 and the remark after Theorem 1.3, with the probabilities `2/d` and `1/d`.
- **Explicit values.** The thresholds `k₀`, `v₀`, `N₀` are only shown to exist. Nothing is proved for a given `k`, and the
  decompositions known for `k = 3, 4, 5, 6` are not in this folder.
- **The proof of the article in large degree.** For Johnson graphs of large degree the formal proof takes another route, for the existence and
  for the number. It puts aside a subgraph of polynomial degree which contains many copies of the pattern without common edges, removes Hamilton
  cycles from the rest until its degree is polynomial, and applies the criterion to the union of the subgraph and what remains; the number is bounded from
  below by an induction over these stages. The sampling, the matrix martingale and the weak sectors of the article are not formalized.
- **The text of the article.** In polynomial degree the formal proof has the architecture of the article, but it is not a transcription.
- **The equivalence of the spectral formulations.** In the criterion the spectral gap is a Poincaré inequality and the norm of a submatrix a
  bound for a bilinear form. That this is the same as in the article is elementary, but not formalized. It matters only for the criterion.

## Independent audit

Three separate AI agents, which had written neither the Lean code nor the article, audited the formal statements. They compared them with the article, proved most of the tests listed above, and found the three standard axioms only. The first two audited the working files, before the number of decompositions of the Johnson graphs of large degree (`Decomp/CountLarge/`) was proved. The third examined that part, the criterion with an explicit pattern (`Decomp/Pattern.lean`) and the statements of `Challenge.lean` in this folder; it also checked that the comparison script rejects altered statements. They did not read the proofs line by line. They used the same AI model as the authors of the code. No human has reviewed the proof.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0). Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

`check.sh` looks for `sorry`, `axiom` and similar words in the sources, compiles all modules, compares `Challenge.lean` with what is proved, and
looks at every declaration of the project: no axiom is declared, and the theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. On Windows, run
it in Git Bash. It has to end with `== All checks passed`. The modules take about 20 seconds each on a desktop computer, most of it to load Mathlib; so
the build should take one to two hours if they are compiled one after the other, and less with several threads. One Lean process needs at most 3.5 GB of memory.

A stronger check submits the compiled code to the kernel once more, module after module:

```bash
bash scripts/kernel_check.sh             # all modules
bash scripts/kernel_check.sh --part 1/4  # a quarter of them
```

The automatic check of the repository ([workflow](../../.github/workflows/exact-hamilton-decompositions.yml)) runs `check.sh` on a new machine
after each change of this folder. The second check by the kernel is an option of the same workflow, started by hand.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Decomp/Statement.lean`, `Decomp/Host.lean`, `Decomp/Count/Statement.lean` | definitions and statements of the library |
| `Decomp/Final/` | the criterion (`Main.lean`), odd graphs and middle levels graphs, Johnson graphs, without hypothesis |
| `Decomp/Count/` | the number of decompositions |
| `Decomp/Commutator/`, `Decomp/Pattern.lean` | the pattern with 8340 places, and its explicit description |
| `Decomp/Sector/`, `Prob/`, `Thin/`, `Round/`, `Mask/` | sectors, local repairs, sparsification, restriction to random places |
| `Decomp/Color/`, `Decomp/Absorb/` | the first phase: absorption |
| `Decomp/Finish/`, `Decomp/Extract/` | the second phase; removal of Hamilton cycles |
| `Decomp/Place/`, `Decomp/Net/`, `Decomp/Reserve/` | placement of the levels, connection of the copies, the reserve |
| `Decomp/Graphs/` | the hypotheses of the criterion for the generalized Johnson graphs |
| `Decomp/Large/`, `Decomp/CountLarge/` | Johnson graphs of large degree: existence, number |
| `Decomp/Meaning.lean`, `Decomp/Tests.lean`, `Examples.lean`, `Count/Examples.lean` | comparison with Mathlib; tests |
| `ArcMarginals/` | random Hamiltonian circuits with prescribed arc marginals, from the folder `arc-marginals` |

The numbers of theorems and lemmas in the comments are those of the article. The corresponding statements can differ in their form.

## Origin of the code

`ArcMarginals/` is copied from the folder [`arc-marginals`](../../arc-marginals/lean) of this repository. Its part `ArcMarginals/VdW/`, a lower bound
for the permanent, is **not original**: it is adapted, with modifications, from
[`nimaanari/formalization-beyond-bethe`](https://github.com/nimaanari/formalization-beyond-bethe) (commit `325cda6`, copyright (c) 2026 Nima Anari,
Apache License 2.0). The proof of Brégman's inequality comes from the folder `circular-schedules`. See [`NOTICE`](NOTICE).

## Use of AI tools

This work relies heavily on AI systems. The proof comes from notes written with Astra 6.3, which contributed the main ideas. The
article, the formalization and its audit are the work of Claude (Anthropic; the model Opus 5.6, used through Claude Code), as separate
agents. The author directed the work. The library `ArcMarginals` is older; the tools used for it are named in its own folder.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The files of `ArcMarginals/VdW/` keep the
copyright of their original author; see [`NOTICE`](NOTICE).
