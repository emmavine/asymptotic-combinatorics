# The maximum permanent of a polystochastic array

Lean 4 proofs for [Emma Vine's article](../article/polystochastic-permanents.pdf), [doi:10.5281/zenodo.25791623](https://doi.org/10.5281/zenodo.25791623).
Start with [Challenge.lean](Challenge.lean). It imports only Mathlib and contains
eleven exercises, each marked by `sorry`. [Solution.lean](Solution.lean) imports the
proofs under the same names without importing the exercises.

## What is proved

Fix a dimension $d\ge 3$. A polystochastic array $\theta$ of order $n$ has
nonnegative real entries and every axial line sums to one. A diagonal of length
$k$ is an unordered set of $k$ cells whose projections to all coordinates are
injective. Write $P_k$ for the sum over such diagonals of the products of their
entries. The full permanent is $P_n$. The [definitions](ArrayPermanents/Statement.lean)
use the normalizations

$$
\mathfrak P=\frac{n(n!)^{d-1}}{n^n},\qquad R=\frac{P_n}{\mathfrak P},\qquad
U_k=\frac{k!\,n^kP_k}{(n)_k^d},\qquad
\kappa=\frac{\sum_x \theta(x)^2}{n^{d-1}},
$$

where $(n)_k$ is the falling factorial. An order is **exceptional** if $d$ is
odd and $n\equiv 2\pmod 4$. All order thresholds may depend on $d$.

### Fractional and integral optima

In dimension three, zero-one polystochastic arrays are exactly the graphs of
Latin squares. Their full permanent counts transversals. The
[identification](ArrayPermanents/Extrema/Integral.lean) and the
[Latin maximum theorem](PerfectCovers/Main.lean) give the limiting integral
optimum $e^{-1/2}/2$ in units of $\mathfrak P$ at exceptional orders.

Choose an abelian group of order $n/2$ and label each of the $d$ parts by
a map to the group with every fibre of size two. Let $G$ be the set of cells
whose labels sum to zero. The corresponding array has weight $1/2$ on $G$
and zero elsewhere.

The following results are in the namespace `ArrayPermanents`.

| Article | Lean theorem | Conclusion |
|---|---|---|
| Theorem 1.1 | `integrality_gap` | At exceptional orders in dimension three the ratio of the unrestricted maximum to the integral maximum tends to $e^{1/4}$. |
| Theorem 1.1 | `explicit_gap` | Every indicated half-valued array has the same limiting ratio to the integral maximum, uniformly in the group and labelling. |
| Theorem 1.2 | `stability_three` | In that range, asymptotic optimality is equivalent to the two estimates below. |

Both ratios have a positive, attained denominator and are strictly greater
than one for all sufficiently large orders in that class. For stability the
same three maps must give both estimates

$$
\sum_{x\notin G}\theta(x)=o(n),\qquad
\sum_{x\in G}(\theta(x)-1/2)^2=o(n^2).
$$

Lean proves two implications with uniform tolerances. The proximity test
compares $R$ to $e^{-1/4}/2$. Since this is the positive limiting maximum,
the test gives the sequence criterion in the article. The maps may vary
along the sequence.

### Maximum in fixed dimension

[Main](ArrayPermanents/Main.lean) proves `maximum_limit`, the normalized maximum
in Theorem 1.3 up to $o(1)$. The proof of
[attainment](ArrayPermanents/Extrema/Attainment.lean) applies at every positive order.

| Dimension | Exceptional orders | All other orders |
|---|---:|---:|
| $d=3$ | $e^{-1/4}/2$ | $e^{-1/2}$ |
| $d\ge 4$ | $1/2$ | $1$ |

- `half_construction` supplies the double-fibre maps at large exceptional
  orders and proves the estimate for every such choice. Even dimensions
  have no exceptional orders.
- `exact_reduction` proves that every maximizer at large nonexceptional
  orders is the indicator of a zero-sum set under bijective labels into
  a finite abelian group $A$ satisfying $d\sum_{a\in A}a=0$.
- `integral_maximum` gives an integral maximizer there and proves that
  every maximizer there is additive and integral.

### Partial diagonals

The three estimates of Theorem 1.4 are uniform over all polystochastic arrays
and all lengths in the stated ranges, including zero.

| Lean theorem | Range | Estimate |
|---|---|---|
| [`partial_three`](ArrayPermanents/Triples/Partial.lean) | $d=3$, $k<n$ | $U_k=\exp(-\kappa k^2/(2n^2))+O(n^{-1/2})$ |
| `partial_higher` | $d\ge4$, $k<n$ | $U_k=1+O_d(n^{1-d/2})$ |
| `partial_correction` | $d\ge4$, $k+2\le n$ | $U_k=1+(-1)^d\kappa k(k-1)/(2n^{d-1})+O_d(n^{2-d})$ |

The cubic estimate follows from [`NearTransversals.weighted_all_sizes`](NearTransversals/LatinEstimates.lean).
Its relative error gives the displayed additive error because the exponential
factor is at most one. The first assertion of Corollary 1.5, `near_diagonal`, gives a diagonal of
length $n-1$ with every selected entry strictly positive for all sufficiently
large orders.

## Proof structure and limits

The [analytic statements](ArrayPermanents/Analytic.lean) are also checked.
`stationary` gives the full-size stationary sum with an existential finite
family of directions. `two_cells` bounds the contribution from diagonals
containing two prescribed distinct cells, retaining both weights. The
[proof by redistribution](ArrayPermanents/Deletion/Bound.lean) passes to
order $n-2$. In particular it does not cancel a possibly zero weight.
The [cubic results](ArrayPermanents/Three/Results.lean) include `maximum_three`,
`half_three` and `exact_three`. These five results bring the axiom checks to
sixteen.

The [higher-dimensional proof](ArrayPermanents/Assembly/Main.lean) uses
the localization method for Steiner systems and parity bounds at the
centre. The [missing-label argument](ArrayPermanents/Extrema/MarkLaw.lean)
uses three fixed marking directions and an upper bound of $1/2$.

The formal claims exclude a formula for arbitrary bounded deletions, a
complete enumeration of stationary classes, the Latin hypercube interpretation,
the finer group expansion and the historical comparisons. The results leave
open universal positivity at full length and the exact exceptional maximizers.
They do not say that every admissible group maximizes or that fractional arrays
have a second-order advantage at exceptional orders in higher odd dimensions.

## Reproducing the checks

Use a standalone copy of this folder with [elan](https://github.com/leanprover/elan),
Git and Bash 4 or newer. On Windows use Git Bash. The manifest and toolchain
pin Mathlib v4.36.0 and Lean 4.36.0. Run these commands from this folder.

```bash
lake exe cache get
bash check.sh
```

Allow several hours for a first build. The last line should be
`== All checks passed`.

- [check.sh](check.sh) scans the proof sources and builds both interfaces and
  all four libraries. Use `bash check.sh --sources-only` for a source scan.
- [CompareStatement.lean](scripts/CompareStatement.lean) compares all eleven
  statement types, thirty definitions and four auxiliary proofs. It also checks
  the inductive predicate `Polystochastic`, its constructor and the recursor
  with its reduction rules.
- [PrintAxioms.lean](scripts/PrintAxioms.lean) checks all sixteen results
  and inspects the compiled declarations, including private bodies. The
  permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
  Lean generates an unsafe reader for the constructor tag of
  `NearTransversals.Kind`. The script checks its name, module, implementation
  link and body and rejects references to it in proof declarations.

The workflow runs `bash check.sh`, which builds [NearTransversals](NearTransversals) (185 modules),
[PerfectCovers](PerfectCovers) (167), [SteinerMatchings](SteinerMatchings) (96)
and [ArrayPermanents](ArrayPermanents) (160) with both interfaces. The option `--stage`
builds one library, if the earlier ones are complete.

After a build, `bash scripts/kernel_check.sh` optionally replays the proofs
with `leanchecker`. The seven parts `--part 1/7` through `--part 7/7` each
cover 87 modules, together covering all 608 library modules and `Solution`.
Use `--list` to see modules or `--targets` to see invocations. Lean 4.36.0
treats a target as a module prefix, so [the script](scripts/kernel_check.sh)
groups `SteinerMatchings.Reading` with its eight descendants and checks the
replay inventory.

## Review and provenance

A separate session of Astra 6.3 audited the formal statements and found
them faithful within the limits above. Local checks used the compiled
objects recorded in the audit for unchanged sources. The four modules
with edited comments were recompiled and their declarations compared.
The public workflow of this repository makes a clean build and compares the statements and the axioms at each change. [comparator.json](comparator.json) lists the targets and
[formalization.yaml](formalization.yaml) records the scope and review status.

## Use of artificial intelligence

The author directed the project and selected the questions and results.
Astra 6.3, used through Codex, developed the original arguments for the fractional maximum. Earlier
work on the Latin square case used Astra 6.3 and Neon. Astra 6.3 also developed the final proofs,
wrote the Lean formalization and the manuscript, and checked references. Separate sessions of the
same model were used for mathematical review and for the audit of the formal statements. Claude Opus
5.6 (Anthropic) was used for a further literature search, a last check of the formal statements and
small edits of the text.
No human expert has reviewed the proofs.

## License

See the [Apache License 2.0](LICENSE) and [NOTICE](NOTICE) for the origin of
the code and the attributions for adapted modules.
