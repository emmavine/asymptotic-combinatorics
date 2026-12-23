# Two conjectures on random minimum spanning trees

This folder contains a formal proof, in Lean 4 with Mathlib, of two conjectures of Frieze, Ruszinkó and Thoma (2000) on the
expected cost of a minimum spanning tree with random edge costs. It is the folder `random-spanning-trees` of
<https://github.com/emmavine/asymptotic-combinatorics>.

The article is Emma Vine, *Two conjectures on random minimum spanning trees* ([doi:10.5281/zenodo.25579907](https://doi.org/10.5281/zenodo.25579907)), in the folder
`random-spanning-trees/article` of the repository.

Let `G` be a connected finite simple graph with `n` vertices, minimum degree `δ` and maximum degree `Δ`. Its edges get
independent costs, uniform on `[0,1]`. Let `L(G)` be the minimum total cost of a spanning tree, and `mst(G)` its mean.

> **Theorem.**
>
> 1. (Conjecture 1.) Fix `C`. If `r ≤ δ ≤ Δ ≤ (1+α) r` with `α ≤ C r^(-1/3)`, then
>    `|mst(G) − ζ(3) n/r| ≤ ε(λ) n/r`, where `λ` is the edge connectivity of `G`, and `ε(λ) → 0` as `λ → ∞`.
> 2. (Conjecture 2.) `mst(G) ≤ (ζ(3) + 1/2 + ε(δ)) n/δ`, where `ε(δ) → 0` as `δ → ∞`.
> 3. (Corollary 2 of the article.) If `Δ ≤ (1+η) δ`, then `|mst(G) − ζ(3) n/δ| ≤ ε(λ, η) n/δ`, where `ε(λ, η) → 0` as
>    `λ → ∞` and `η → 0`.
> 4. (Theorem 1 of the article, separation of the cost.) Let `1 ≤ d ≤ δ` be an integer and let `H` be the quotient of `G`
>    by its `⌈√d⌉`-blocks. For every `p ≥ 1`, the `L^p` norm of `L(G) − (n/d) A(G,d) − L(H)` is at most `ε_p(d) n/d`, and
>    `H` has at most `(1 + ε_p(d)) n/d` vertices, where `ε_p(d) → 0` as `d → ∞`. The number `A(G,d)` is defined by a
>    branching process.
> 5. The partition into `h`-blocks exists and does not depend on the order of the divisions.

The functions `ε` do not depend on `G` or `n`. No hypothesis is assumed.

## What is proved, and what is not

Proved in Lean: the theorem above, exactly as stated in [`Challenge.lean`](Challenge.lean). This covers Theorem 1,
Corollary 2 and Corollary 3 of the article, and Conjecture 1 in its original form.

**Not** formalized, although it appears in the article:

- Theorem 4: the better constants when every cut has at least `2q` edges or when `G` is bipartite, and their optimality;
- Theorem 5: the criterion for regular graphs;
- Theorem 6: dense graphs and graph limits;
- the sharpness of the constant `1/2` in Conjecture 2 (ring of cliques), which is an example and not part of the conjecture;
- the intermediate lemmas of the article as they are written there.

The errors `ε` are not explicit in the statements.

## Differences with the article

The formal proof establishes the same statements by arguments which are not always those of the article.

- Everything is reduced to sets of open edges with the Bernoulli law, by Kruskal's formula. The decay of the number of
  components comes from Russo's formula and a differential inequality, instead of exponential clocks and conditional
  expectations.
- The components are explored edge by edge. The generating function of the size of a component is compared with sub- and
  supersolutions of the equation of the branching process, instead of a coupling.
- `∫ E(1/|T|) dx = ζ(3)` is proved by exchanging integrals, without the Borel law.
- The inequality of Efron–Stein type is applied to the number of components at each cost level, and then integrated, instead
  of to the cost itself. The binomial variable `J` of the article is not used.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib, and states
`SpanningTree.conjectureOne`, `conjectureTwo`, `highConnectivity`, `separation` and `blocksUnique`. Its five `sorry` are
intentional: they are the statements to be proved. The proofs, with the same names, are reached through
[`Solution.lean`](Solution.lean). [`comparator.json`](comparator.json) describes this pair for Comparator.
[`formalization.yaml`](formalization.yaml) records sources, authorship, use of AI and review status.

Some conventions of Lean deserve attention.

- Vertex types are finite, and connected graphs are nonempty. For the graph with one vertex, `δ = 0`, `mst = 0` and
  `n / 0 = 0` in Lean, so the statements hold trivially.
- `minTreeCost` is an infimum over the spanning trees and `mst` is an integral. In Mathlib, an infimum over an empty set of
  reals and the integral of a function which is not integrable are `0`. `Audit/Sanity.lean` proves that this does not occur
  for connected graphs: the minimum is attained, and the cost is integrable. It also proves this for the quotient and for the
  integrals which define `A(G,d)`.
- The `L^p` norm of Mathlib (`eLpNorm`) is `∞` for a function which is not measurable, so statement 4 contains measurability.
- `G.IsEdgeConnected l` means that `G` stays connected when fewer than `l` edges are removed. The statements hold for every
  such `l`, in particular for `l = λ`.

Other checks of the definitions, proved in Lean:

- `frieze`: `mst(K_n) → ζ(3)` (theorem of Frieze, 1985), deduced from statement 3;
- `mst_of_isTree`: `mst(G) = (n−1)/2` if `G` is a tree;
- `localConstant_regular`: `A(G,d) = ζ(3)` if `G` is `d`-regular;
- `zeta3_eq`: `zeta3` is the value at `3` of the Riemann zeta function of Mathlib;
- `quotientCost_bot`, `quotientCost_top`: the quotient by single vertices has the cost of `G`; the quotient by one part costs `0`;
- `complete_hypotheses`, `completeMinusEdge_hypotheses`: complete graphs satisfy the hypotheses of statement 1 for every `λ`,
  and complete graphs minus one edge, which are not regular, satisfy those of statement 3.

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
program `leanchecker` that comes with Lean. The 24 modules of this folder have been accepted by it, one at a time (about 17 minutes in all):

```bash
bash scripts/kernel_check.sh                              # all modules, one after the other
bash scripts/kernel_check.sh SpanningTree.Separation      # one module
```

Do not run `leanchecker SpanningTree`: it checks all modules at the same time, which can exhaust the memory. Mathlib is
taken as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `SpanningTree/Statement.lean`, `Main.lean` | the same statements, used by the proof; the main theorems together |
| `Audit/Sanity.lean` | checks of the definitions |
| `SpanningTree/Components.lean`, `Kruskal.lean`, `Bernoulli.lean`, `Costs.lean` | components, Kruskal's formula, random edges |
| `SpanningTree/Cuts.lean`, `Blocks.lean`, `Degrees.lean`, `BlockPartition.lean` | cuts, blocks, the quotient |
| `SpanningTree/Exploration.lean`, `Zeta.lean`, `Local.lean`, `Branching.lean`, `Typed.lean` | small costs, branching processes, `ζ(3)` |
| `SpanningTree/Mean.lean`, `Variance.lean`, `Moments.lean`, `Asymptotic.lean` | mean, variance, `L^p` bounds, choice of the parameters |
| `SpanningTree/Bridge.lean`, `Corollaries.lean`, `ConjectureOne.lean`, `Separation.lean` | from simple graphs to multigraphs; the theorems |

## Origin of the code

The files were written for this project, on top of Mathlib. No code from another formalization is included.

## Use of AI tools

This work relies heavily on AI systems. The original manuscript was prepared with Astra (versions 6.2 and 6.3). Claude
(Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code) was then used to prepare the present version of the
article, including the statement and the proof of the two conjectures as corollaries, and the formal proof. The author, Emma
Vine, directed the work. No human expert has reviewed it. The statements above have been checked by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
