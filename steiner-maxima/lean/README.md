# Steiner systems with the most parallel classes

Emma Vine · [Manuscript](../article/steiner-maxima.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean)

A parallel class partitions the **points** into blocks. A resolution partitions
the **blocks** into parallel classes. This development counts parallel classes.

## Theorem 1.1

For every sufficiently large integer $a$, the following are the unique
maximizers up to isomorphism among Steiner systems with the indicated
parameters. All three conclusions include a relative asymptotic formula
for the maximum.

| Block size | Number of points | Maximizing blocks | Theorem in `SteinerMaxima` |
| --- | --- | --- | --- |
| 3 | $3^a$ | Lines of ternary affine space | `affine_triples` |
| 3 | $4^a-1$ | Lines of binary projective space of dimension $2a-1$ | `projective_triples` |
| 4 | $2^a$ | Planes of binary affine space | `affine_quadruples` |

For $d$ the block size and $n$ the number of points, define

$$
T_d(n)=\frac{n!}{(n/d)!\,[d!\,(n+1-d)]^{n/d}}.
$$

The maximum is asymptotic to $e^{-1/3} n T_3(n)$ for triples and to
$n T_4(n)$ for quadruples. The result leaves the numerical threshold,
the maximizers at other orders and the second maximum open.

## Reading the statements

Start with [Challenge.lean](Challenge.lean), which imports only Mathlib.
Each of the three exercises is proved under the same name through
[Solution.lean](Solution.lean). The placeholders in the exercises mark
the statements to be proved. The solution never imports the exercises.

* `SteinerMatchings.IsDesign` requires that every block have size $d$ and
  every $(d-1)$-set belong to exactly one block. The ground set is
  `Fin n`. The finite set of blocks has no repeated member.
* `classes d E` counts unordered sets of $n/d$ pairwise disjoint blocks.
  Here $d$ divides $n$ once the order is large enough. This explains
  both the use of integer division and the falling factorial in
  `SteinerMatchings.mainTerm`, which becomes $n!$ in `scale`.
* `Coordinates` gives every point a different label and specifies the
  image. All vectors occur except that zero is omitted for projective
  lines. The blocks in `Model` are exactly the sets of $d$ points whose
  vectors sum to zero. A choice of labels identifies the underlying
  geometry up to isomorphism.
* `Optimal` asserts membership in the class of systems and comparison
  with every other system of the same parameters. `AtOrder` combines
  existence of a model, both directions of the characterization, and a
  relative estimate for each model. The tolerance precedes the threshold.
  The threshold precedes the dimension, the system and the labels.

## Proof map

[Main.lean](SteinerMaxima/Main.lean) combines the inputs to
[the reduction](SteinerMaxima/Skeleton.lean). Its intermediate result
`maxima` obtains a common threshold for the three families.

| Step | Where to read |
| --- | --- |
| A family of directions and a formula allowing up to eight deleted points | [Assembly](SteinerMaxima/Assembly/Conclusion.lean), [Kernels](SteinerMaxima/Kernels/Conclusion.lean), [Limit](SteinerMaxima/Limit/Sectors.lean) |
| Row recurrence, summable bound and evaluation at fixed degree | [Equations](SteinerMaxima/Equations), [Decay](SteinerMaxima/Decay), [Rank](SteinerMaxima/Rank) |
| Estimates on the models and near equality in the counting bound | [Profiles](SteinerMaxima/Profiles/Conclusion.lean) |
| Construction of coordinates from the near equality case | [Rigid](SteinerMaxima/Rigid/Conclusion.lean) |
| Existence and strict loss under a small nonempty change of blocks | [Geometry](SteinerMaxima/Geometry/Conclusion.lean) |

The formal proof evaluates linear tests by shifting the degree of the
row coefficient. Its summable estimate keeps one required letter
distinguished. The reconstruction step uses the specified family of
orders. The strict comparison uses a lower bound after deleting one
model block and an upper bound after deleting two disjoint blocks.
The full two-sided estimate with one block deleted, the example on
27 points, the Stirling reformulation and the historical discussion are
outside the three statements.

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
The proof libraries contain 35,668 source lines, including comments.

| Library | Modules | Lines |
| --- | ---: | ---: |
| NearTransversals | 117 | 11,830 |
| PerfectCovers | 34 | 2,911 |
| SteinerMatchings | 70 | 6,834 |
| SteinerMaxima | 174 | 14,093 |

[CompareStatement.lean](scripts/CompareStatement.lean) checks the three
types, the values and types of the 17 definitions including the instance,
and the auxiliary proof generated by Lean. It also checks that the
exercise placeholders have been replaced by proofs.
[PrintAxioms.lean](scripts/PrintAxioms.lean) prints the axioms, reads
private declarations in the proof libraries and checks the dependencies
against `propext`, `Classical.choice` and `Quot.sound`. Lean emits four
additional runtime definitions for a constructor index and three recursive
functions. The check rejects any reference to them from the safe declarations.

For a separate kernel replay after the build, run
`bash scripts/kernel_check.sh`. To distribute it over four machines, run
`bash scripts/kernel_check.sh --part 1/4` through
`bash scripts/kernel_check.sh --part 4/4`, once per part.
For one module use `bash scripts/kernel_check.sh SteinerMaxima.Main`.
A kernel replay is a separate operation from printing axioms.

The [comparator configuration](comparator.json) lists the three targets.
[Formalization metadata](formalization.yaml) describes the scope,
provenance and reviews. The author directed the project. Astra 6.3, used
through Codex, developed the original arguments. Astra 6.3 also
developed the common proof, the manuscript and the formalization. Separate
sessions carried out mathematical review and the formal audit. Claude Opus
5.6 was used for a further literature search, a last check of the formal
statements and small edits. No human expert has reviewed the proofs.

## License

Apache License 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE) for the
origin of the code. Mathlib is a separate dependency.
