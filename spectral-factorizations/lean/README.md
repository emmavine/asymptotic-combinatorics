# One-factorizations under a one-sided spectral gap

Emma Vine

[Paper](../article/spectral-factorizations.pdf) · [Statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Six theorems](SpectralFactors/Main.lean)

## What is proved

Let G be a finite simple d-regular graph on a positive even number n of vertices.
Write its real adjacency eigenvalues in decreasing order, with multiplicities.
For some absolute a > 0 and all sufficiently large d, the upper bound
λ₂ ≤ (1 − d^(−a))d implies a partition of the edges into d perfect matchings.
The least eigenvalue is unrestricted.

Write col(G) for the number of such partitions with the factors numbered.
There are absolute a, c, K > 0 and a degree threshold such that under the
same form of upper bound we have col(G) > 0 and

    | log(col(G)) / (nd/2) − (log d − 2) | ≤ K d^(−c).

The threshold is chosen before the vertex type, the order and the graph.
Both conclusions also follow from the edge expansion condition that every
set S of at most n/2 vertices has at least d^(1−a)|S|/2 boundary edges.

The declarations below are in the namespace `SpectralFactors`.

| Hypothesis | Existence | Positivity and counting |
|---|---|---|
| Second largest eigenvalue, Theorems 1.1 and 1.2 | `eigen_existence` | `eigen_counting` |
| Edge expansion, Theorem 1.3 | `boundary_existence` | `boundary_counting` |
| Rayleigh inequality on zero-sum real functions | `existence` | `counting` |

An edge is an unordered two-element set. A factorization is a function from
`Fin d` to sets of edges that are 1-regular and partition the graph. The count
is a finite cardinality. The denominator is computed in the reals. The
positive-count assertion excludes any contribution from the convention for
the logarithm of zero. The adjacency matrix is real. `SecondGap` uses index 1
in Mathlib's zero-based decreasing list `Matrix.IsHermitian.eigenvalues₀`.

The constants in the six statements are existential. The paper gives
possible choices of exponents. The formal statements specify no numerical
degree threshold. The estimate concerns the logarithm per edge. A relative
asymptotic for the number of factorizations, a fixed-degree result, and a
constant additive spectral gap are outside its scope. The conversion to
unnumbered factors, introductory example and historical comparisons are
outside these six declarations.

## Reading the proof

* [Definitions](SpectralFactors/Statement.lean), [edge expansion](SpectralFactors/Skeleton.lean)
  and [the ordered spectrum](SpectralFactors/Spectrum/Data.lean) give the formulation.
  The proof goes from the [second eigenvalue](SpectralFactors/Spectrum/Rayleigh.lean)
  to the [cut bound](SpectralFactors/Gap/Rayleigh.lean).
* The [first construction](SpectralFactors/NearCount/Final.lean) uses a maximum cut,
  biased bisections and integer transfers. It proves existence without any
  assumption on the number of edges left inside the cut. When that number is
  small it gives the required lower bound on the count as well.
* For the other graphs, [partial colourings](SpectralFactors/Nibble/Final.lean)
  are counted with local bounds on the missing colours. A regular reserve
  [completes them](SpectralFactors/Far/Final.lean). The previously proved
  existence theorem handles the remaining regular graph.
* The [upper bound](SpectralFactors/Upper/Final.lean) comes from pairs of
  perfect matchings and the permanent. The [last step](SpectralFactors/Asymptotic/Final.lean)
  combines the two lower bounds with the upper bound.

The 347 proof modules comprise 317 under `SpectralFactors/`, 28 under
`ArcMarginals/` and two under `Decomp/`. They contain 33,605 lines in all.
The only external library needed for the statements is Mathlib.

## Reproducing the checks

Use a standalone copy with Bash, Python 3.10 or later and Lean's Elan
toolchain manager. [lean-toolchain](lean-toolchain) selects Lean 4.36.0.
The [Lake manifest](lake-manifest.json) pins Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and fixes its dependencies.
From this directory run

```sh
lake exe cache get
bash check.sh
```

The first command obtains the Mathlib cache. Allow several hours for an
initial build on a small machine. This is a planning estimate. The local
checks of the entry points and scripts reused compiled proof modules.

The checks proceed as follows.

1. [Scan the sources](scripts/check_sources.py) and follow imports from
   `Solution`. The six deliberate `sorry` placeholders are confined to
   the theorem statements in `Challenge`, which imports Mathlib alone.
2. Build the libraries and both entry points. The proof never imports
   `Challenge`. Its six expected warnings belong to the separate statement file.
3. [Compare the compiled declarations](scripts/CompareStatement.lean).
   The six types and all 20 supporting definitions must agree. Lean generates
   a proof of the constraint on the numeral 2. Splitting the definitions
   across files gives this proof two names. The script checks the types and
   bodies of the proofs before identifying these names in one definition.
4. [Inspect the axioms and private declarations](scripts/PrintAxioms.lean).
   All six results depend on exactly `propext`, `Classical.choice` and
   `Quot.sound`. The check rejects local axioms, unsafe declarations,
   opaque declarations and unresolved proofs.

After building, `bash scripts/kernel_check.sh` requests an optional second
kernel pass, one proof module at a time. For a quarter of the modules use
`bash scripts/kernel_check.sh --part 1/4`, and similarly for 2, 3 and 4.
The second pass is separate from the checks above.
[comparator.json](comparator.json) lists the six statements for Comparator.
[formalization.yaml](formalization.yaml) records the scope and provenance.

## Background and review

[Ferber and Jain](https://arxiv.org/abs/1803.10361) asked for the exponential
base in the counting problem for pseudorandom graphs.
[Ferber, Frederickson, Mao, Yepremyan and Zhu](https://arxiv.org/abs/2410.12981)
proved existence under a bound on the absolute values of all nonprincipal
eigenvalues. [Ferber, Jain and Sudakov](https://arxiv.org/abs/1803.10360)
used a regular reserve in a dense counting problem. See the paper for the
precise hypotheses and attribution.

The author directed the project. Astra 6.3, used through Codex, developed
the original arguments. It was also used for
the sampling and transfer arguments, the counting proof, the manuscript,
the formalization and reference checks. Separate sessions of the same model
reviewed the arguments and manuscript and audited the six
statements, including non-vacuity tests
and comparison with Mathlib's perfect matchings. The audit witnesses are
separate from the six public results. Claude Opus 5.6 was used for a last literature
search, a last check of the formal statements and small edits. No human expert has reviewed the proofs.

## License

[Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for the reused
combinatorial libraries and the port of Nima Anari's work on permanents.
