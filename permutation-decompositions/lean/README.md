# Hamilton decompositions of transposition graphs and Cartesian products

Emma Vine · [Manuscript](../article/permutation-decompositions.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean)

For all sufficiently large $n$, the $n!$ permutations admit an exact
Hamilton decomposition both when every transposition is allowed and
when only consecutive positions can be exchanged. This covers both
parities. The corresponding conjectures are due to Shi and Niu for
all transpositions and to Shi and Lu for consecutive transpositions,
following the attribution by Shi, Niu and Lu. The paper describes
the prior results of Shi, Niu and Lu and of Beggas and Neggazi.

## What is proved

On a fixed labelled graph $G$, write $\mathcal D(G)$ for the number
of partitions of the edges into $\lfloor D/2\rfloor$ Hamilton cycles
and one additional perfect matching if $D$ is odd. Each of the five
statements proves regularity of degree $D$, positivity of this count
and, for $N$ vertices,

$$
\left|\log\mathcal D(G)-\frac{ND}{2}(\log D-2)\right|\le\varepsilon ND .
$$

| Paper | Graph family | Degree | Theorem in `PermutationDecompositions` |
| --- | --- | --- | --- |
| 1.1 | All transpositions | $n(n-1)/2$ | `complete_transpositions` |
| 1.1 | Adjacent transpositions | $n-1$ | `bubble_sort` |
| 1.2 | Generators on $n$ letters with small supports and low incidence | Number of generators | `small_supports` |
| 1.3 | Cartesian product of $r$ connected regular graphs | Sum of degrees | `many_factors` |
| 1.4 | Cartesian power of the Petersen graph | $3r$ | `petersen_powers` |

The order threshold follows the fixed parameters and $\varepsilon>0$.
It precedes the choice of graph. The estimate determines the count
up to a factor $\exp(o(ND))$. The results leave small orders and
explicit thresholds open.

## Reading the statements

[Challenge.lean](Challenge.lean) imports only Mathlib. Its five theorem
placeholders are the exercises. [Solution.lean](Solution.lean) imports
the proofs under exactly the same names, independently of the exercises.

* `exactPartitions` counts collections of edge sets. Undirected edges
  are unordered pairs. Cycles have no preferred start or direction
  and no ordering within the decomposition. A Hamilton cycle is given
  by a Mathlib walk and a perfect matching by a subgraph.
* `cayley` uses right multiplication. `adjacentSwaps` takes consecutive
  positions in a linear order, without wraparound.
* `Sparse` uses a faithful representation whose image contains the
  alternating group, so the image is $A_n$ or $S_n$. The generating
  set is symmetric and excludes the identity. Fix an integer $s\ge 2$.
  Each generator moves at most $s$ letters. At most $D/(3402s)$
  generators move any one letter.
* `ManyFactors` fixes $C>0$ and $0<\eta<1$. Every factor has at most
  $r^C$ vertices and degree between $1$ and $D^{1-\eta}$. There is
  no assumption of a Hamilton cycle in any factor. Vertices of
  `petersen` are the ten pairs from a five-element set, with disjoint
  pairs adjacent.

## Proof map

[Main](PermutationDecompositions/Main.lean) and
[PermutationResult](PermutationDecompositions/PermutationResult.lean)
combine the estimates. The common input is the counting criterion
from E. Vine, [Exact Hamilton decompositions of odd graphs, middle levels graphs and generalized Johnson graphs](https://doi.org/10.5281/zenodo.25769140),
Theorem 4.3. The supporting proofs are included.

| Step | Where to read |
| --- | --- |
| Counting criterion and interpretation of the partitions | [Criterion](PermutationDecompositions/Criterion.lean), [Meaning](PermutationDecompositions/Meaning.lean) |
| Embedding by commuting moves on disjoint coordinates | [Cube](PermutationDecompositions/Cube/Conclusion.lean) |
| Local norm by orientation and the two energy bounds | [Local](PermutationDecompositions/Local/Conclusion.lean), [Gap](PermutationDecompositions/Gap/Conclusion.lean) |
| Permutations, short words and the two generating sets | [Permutations](PermutationDecompositions/Permutations/Conclusion.lean), [Words](PermutationDecompositions/Words/Bound.lean), [CayleyEnergy](PermutationDecompositions/CayleyEnergy/Conclusion.lean), [Swaps](PermutationDecompositions/Swaps/Reduction.lean) |
| Factors and Petersen powers | [ProductMoves](PermutationDecompositions/ProductMoves/Conclusion.lean), [ProductEnergy](PermutationDecompositions/ProductEnergy/Conclusion.lean), [Petersen](PermutationDecompositions/Petersen/Conclusion.lean) |
| Uniform thresholds | [Scale](PermutationDecompositions/Scale/Conclusion.lean), [Products](PermutationDecompositions/Products/Conclusion.lean) |

The formal proof restricts the cube embedding to the required pattern
and uses the gap in quadratic form. For short words, it proves
stabilization under conjugation by generators. The historical discussion
and the observation that the Petersen graph itself lacks a Hamilton
cycle are outside the five formal statements.

## Checking the proofs

Use Lean 4.36.0, Mathlib v4.36.0 and Bash in a separate working copy of
this folder. The pinned revisions are in [lean-toolchain](lean-toolchain)
and [lake-manifest.json](lake-manifest.json). With Elan installed and
the usual access to the Mathlib cache, run

```bash
lake exe cache get
bash check.sh
```

The check builds 395 library modules. Allow several hours for a first
build, depending on the machine and cache. This is a planning estimate.
The local audit used existing objects for the supporting libraries.
The proof libraries contain 89,485 source lines, including comments.

| Library | Modules | Lines |
| --- | ---: | ---: |
| ArcMarginals | 165 | 47,434 |
| Decomp | 179 | 37,969 |
| PermutationDecompositions | 51 | 4,082 |

[CompareStatement.lean](scripts/CompareStatement.lean) compares the five
theorem types and the 38 supporting declarations including the ones
generated by Lean. It also checks that the
exercise placeholders have been replaced by proofs.
[PrintAxioms.lean](scripts/PrintAxioms.lean) prints the axioms, reads
private declarations in the proof libraries and checks the dependencies
against `propext`, `Classical.choice` and `Quot.sound`. Lean emits 42
runtime definitions for recursive functions and constructor indices. The check rejects any reference to them from the safe declarations.

For a separate kernel replay after the build, run
`bash scripts/kernel_check.sh`. To distribute it over four machines, run
`bash scripts/kernel_check.sh --part 1/4` through
`bash scripts/kernel_check.sh --part 4/4`, once per part.
For one module use `bash scripts/kernel_check.sh PermutationDecompositions.Main`.
A kernel replay is a separate operation from printing axioms.

The [comparator configuration](comparator.json) lists the five targets.
[Formalization metadata](formalization.yaml) describes the scope,
provenance and reviews. The author directed the project. Astra 6.3, used
through Codex, developed the original arguments. Astra 6.3 also
developed the common proof, the manuscript and the formalization. Separate
sessions carried out mathematical review and the formal audit. Claude Opus
5.6 was used for a further literature search, a last check of the formal
statements and small edits. No human expert has reviewed the proofs.

## License

Apache License 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE) for the
origin of the code, including the port of Nima Anari's work in
[ArcMarginals/VdW](ArcMarginals/VdW). Mathlib is a separate dependency.
