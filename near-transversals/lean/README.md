# Counting partial transversals in Latin squares and matchings in Steiner triple systems

Lean 4 proofs accompanying [Emma Vine’s article](../article/near-transversals.pdf), [doi:10.5281/zenodo.25770847](https://doi.org/10.5281/zenodo.25770847).
The estimates hold for **every** Latin square or Steiner triple system of sufficiently
large order, uniformly in the size of the partial configuration.

Start with [`Challenge.lean`](Challenge.lean). It imports only Mathlib and defines the
objects, counts and error bounds. Its four `sorry` mark the exercises.
[`Solution.lean`](Solution.lean) imports the proofs under the same names.
All names below have prefix `NearTransversals.`.

| Theorem | Conclusion | Proof |
|---|---|---|
| `theorem_one` | Theorem A. Both error bounds for both counting problems, with one constant and one threshold | [SteinerEstimates](NearTransversals/SteinerEstimates.lean) |
| `near_existence` | A partial transversal of size `n − 1` exists in every sufficiently large Latin square | [LatinEstimates](NearTransversals/LatinEstimates.lean) |
| `weighted_all_sizes` | Theorem C, first estimate. Uniform relative error for partial permanents in dimension three | [LatinEstimates](NearTransversals/LatinEstimates.lean) |
| `weighted_refined` | Theorem C, second estimate. Sharper normalized error for the same arrays when `k ≤ n − 2` | [LatinRefined](NearTransversals/LatinRefined.lean) |

The proof of `near_existence` uses `near_estimate`, the specialization of
the Latin estimate to size $n-1$, in the same file.

## What the estimates count

A partial transversal is a set of cells with distinct rows, columns and symbols.
A matching is a set of pairwise disjoint blocks. Both counts are unordered.
A three-dimensional polystochastic array has nonnegative real entries and every
axial line sums to one. Its partial permanent sums the products of the entries
over sets of size $k$ with distinct indices in each coordinate. Zero entries
are allowed.

Write $(n)_r = n(n-1)\cdots(n-r+1)$, with $(n)_0=1$, and put

$$
A_{n,k} = \frac{(n)_k^3}{k!\,n^k}, \qquad
B_{n,k} = \frac{(n)_{3k}}{k!\,(6n)^k}, \qquad
\kappa(w) = \frac{1}{n^2}\sum_{i,j,z} w_{ijz}^2.
$$

| Quantity $X$ | Sizes | Main term $\mu$ | Factor $b$ | Free positions $h$ |
|---|---|---|---|---|
| Partial transversals $T_k(L)$ | $0\le k<n$ | $A_{n,k}\exp(-k^2/(2n^2))$ | $A_{n,k}$ | $3(n-k)$ |
| Steiner matchings $M_k(S)$ | $0\le k<\lfloor n/3\rfloor$ | $B_{n,k}\exp(2k/n-3k^2/n^2)$ | $B_{n,k}$ | $n-3k$ |
| Weighted partial permanent $P_k(w)$ | $0\le k<n$ | $A_{n,k}\exp(-\kappa(w)k^2/(2n^2))$ | $A_{n,k}$ | $3(n-k)$ |

The two inequalities are

$$
|X-\mu| \le \frac{C}{\sqrt n}\, \mu,
\qquad
|X-\mu| \le C b\begin{cases}
1 / \sqrt n & h=3,\\
1 / n       & h\ge 4.
\end{cases}
$$

The second bound measures the error after division by the positive factor $b$.
For the first two rows, the same $C>0$ and order threshold apply throughout.
The weighted bounds have separate constants and thresholds. The predicate
`AllSizes` is true for every pair of natural numbers, so the sole size condition
in `weighted_all_sizes` is $k<n$.

## Reading the proofs

[`Reduction.lean`](NearTransversals/Reduction.lean) takes the indicator array of
a Latin square and proves that its partial permanent counts partial transversals
and that $\kappa=1$. The same file turns the estimate at $k=n-1$ into existence.
For Steiner systems, [`SingleArray.lean`](NearTransversals/SingleArray.lean)
constructs the incidence array. [`MatchMass.lean`](NearTransversals/MatchMass.lean)
accounts for the order of the blocks and the six orientations of each triple.

The two proofs then use the following modules.

| Step | Arrays | Steiner systems |
|---|---|---|
| Cover near-maximizers by stationary directions | [Separation](NearTransversals/Separation.lean) | [SingleGeometry](NearTransversals/SingleGeometry.lean) |
| Recover the count from a Gaussian pairing | [Extraction](NearTransversals/Extraction.lean) | [MatchExtraction](NearTransversals/MatchExtraction.lean) |
| Bound the residual term | [Localization](NearTransversals/Localization.lean) | [SingleLocalization](NearTransversals/SingleLocalization.lean) |
| Compute the exponential correction | [ConstantSector](NearTransversals/ConstantSector.lean) | [SingleConstant](NearTransversals/SingleConstant.lean) |
| Bound the remaining directions | [MixedSector](NearTransversals/MixedSector.lean) | [SingleMixed](NearTransversals/SingleMixed.lean) |

[`ChoiceParameters.lean`](NearTransversals/ChoiceParameters.lean) supplies the
common parameter choices. [`RefinedAssembly.lean`](NearTransversals/RefinedAssembly.lean)
sums the contributions with the improved error for $h\ge4$.
The formal proof establishes the deformation identity by integration by parts
and uses a recurrence for the signed contributions from disjoint supports.
The article invokes Stokes' theorem and sums over component sizes directly.

## Scope and checks

The theorems give no practical numerical threshold. They exclude $k=n$ in the
Latin and weighted cases and $k=\lfloor n/3\rfloor$ in the Steiner case, including
when $3$ does not divide $n$. The deletion argument for both full-size upper
bounds in Corollary B is a paper deduction. Claims about extremizers, prescribed
deletions and higher-dimensional statements lie outside this formalization.
The formal proofs establish the stated conclusions. The exposition and deductions
in the article require separate review.

An independent agent using Astra 6.3 compared the underlying formal statements
with the mathematical sources, checked examples and inspected proof dependencies
and axioms before packaging. Another agent reviewed the manuscript and its
corrections. No human expert has reviewed the work.

## Reproducing the checks

Use a standalone copy of this folder, [elan](https://github.com/leanprover/elan),
Git and Bash. [`lean-toolchain`](lean-toolchain) and
[`lake-manifest.json`](lake-manifest.json) pin Lean 4.36.0 and Mathlib v4.36.0.
From this folder, run

```bash
lake exe cache get
bash check.sh
```

The first command obtains compiled Mathlib files. The final line of a successful
check is `== All checks passed`.

A local rebuild with Lean and cached Mathlib took about 42 minutes for the
185 proof modules in series. Checking the two entry points and running the
two Lean scripts took about another 80 seconds. The scripts confirmed
agreement of all four statements and found only the three standard axioms
listed below. Build time with Lake depends on hardware and parallelism.

1. [`check.sh`](check.sh) scans the proof sources and builds the library and both entry points.
2. [`CompareStatement.lean`](scripts/CompareStatement.lean) compares the definitions
   and theorem types across the two entry points.
3. [`PrintAxioms.lean`](scripts/PrintAxioms.lean) inspects compiled declarations,
   including private bodies. It checks the compiler-generated constructor index for
   `Kind` and restricts the axioms of each conclusion to `propext`, `Classical.choice`
   and `Quot.sound`.

An optional second kernel pass checks the compiled proof modules one at a time.

```bash
bash scripts/kernel_check.sh
```

The options `--part 1/2` and `--part 2/2` split that pass into disjoint halves.
[`comparator.json`](comparator.json) lists the targets for Comparator and
[`formalization.yaml`](formalization.yaml) records the scope and review status.

## Use of AI and license

The author directed the work, which made extensive use of AI systems.
Astra 6.3 and Neon contributed the initial ideas and proofs.
Astra 6.3, used through Codex, wrote the Lean formalization, the exposition and the code package,
and did mathematical checks and literature searches.
Other agents using Astra 6.3 performed independent checks. Claude Opus 5.6 was used for a further
literature search and a last check of the formal statements.

The code is available under the [Apache License 2.0](LICENSE).
[`NOTICE`](NOTICE) records the provenance of the adapted definitions, lemmas
and verification tools.
