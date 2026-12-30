# Positive permanents of polystochastic arrays with diffuse mass

Emma Vine · [Manuscript](../article/positive-permanents.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean)

A polystochastic array of order $n$ and dimension $d$ is a nonnegative
array with sum one along each line. A full diagonal is an unordered set
of $n$ cells whose projections are injective in every coordinate. Write
$P$ for the sum over full diagonals of the products of their entries and
$U=P n^n/(n!)^{d-1}$ for its normalization. All asymptotic statements
are for fixed $d\ge 3$.

## Results

* Give a cell $x$ probability $w(x)/n^{d-1}$. If the event $nw(x)\le C$
  has probability at least $\alpha$ for fixed $C,\alpha>0$, then
  $U\le C/\alpha+o(1)$. For even $d$ or odd $n$, at sufficiently large
  orders $U$ is also bounded below by a positive constant.
* If $n=2^t m$ for fixed $t\ge1$ and odd $m$, the mean of $(nw)^2$
  over all cells can instead be bounded by $2^t-\varepsilon$ for fixed
  $\varepsilon>0$. This gives two positive bounds on $U$ in all
  dimensions under consideration. For odd $d$ there are examples with
  zero permanent at equality with $2^t$.
* For a $d$-partite $d$-uniform hypergraph with $n$ vertices per part,
  require exactly $r$ extensions of each choice from $d-1$ distinct
  parts. The number of perfect matchings is of order
  $(n!)^{d-1}(r/n)^n$ if $r/n$ has a fixed positive lower bound and
  either $d$ is even or $n$ is odd. At the orders in the preceding
  paragraph the same conclusion holds when $r/n\ge 2^{-t}+\eta$
  for fixed $\eta>0$.
* Under the floor $w(x)\ge\delta/n$ on all entries, let $A$ be
  $\exp(-\sum_x w(x)^2/(2n^2))$ for $d=3$ and $1$ otherwise.
  The worst absolute difference between $U$ and $A$ tends to zero
  exactly when $n\delta-\log n\to+\infty$. The worst shortfall
  $(A-U)_+$ tends to zero exactly when $n\delta\to+\infty$.

The order threshold precedes the choice of array or hypergraph.
The results give no numerical order threshold and no unrestricted
existence theorem for transversals in Latin squares of odd order.
A Latin square has no mass in the first event once $n>C$.

## Proof map

[Challenge.lean](Challenge.lean) imports only Mathlib. Each of its
sixteen exercises is proved under the same name through
[Solution.lean](Solution.lean), which imports no exercise. The proofs
are in the namespace `PositivePermanents`. The top-level modules are
[Principal](PositivePermanents/Principal.lean) and [Main](PositivePermanents/Main.lean).

| Paper | Names to look up |
| --- | --- |
| Theorem 1.1 and Proposition 3.1 | `diffuse`, `bounded` |
| Counts with equal codegrees | `dense_counting`, `dyadic_counting` |
| Theorem 1.2 | `dyadic_lower`, `dyadic_example`, upper bound from `bounded` |
| Theorem 2.1 and the second moment bound | `spectral`, `zero_condition`, `below_two`, `centered_bound` |
| Lemma 6.2 | `mixture_identity`, `mixture_profiles` |
| Theorem 6.1 | `noise_thresholds`, `noise_window`, `minimum_limit` |
| Proposition 6.3, uniform error | `minimum_error` |

The [three-dimensional](PositivePermanents/Three) and
[higher-dimensional](PositivePermanents/Higher) estimates are combined
in [Sectors](PositivePermanents/Sectors). A [Gram matrix bound](PositivePermanents/Gram)
limits the number of significant terms. [Bounded](PositivePermanents/Bounded)
reduces the problem to a sum in a finite group.
[Blocks](PositivePermanents/Blocks) proves the correction lemma using
a direct sumset bound sufficient for Hall's theorem. For the spectral
estimate any upper bound for the centred correlation can be used.

The identity at all partial sizes is `Mixture.partial_identity`.
The threshold proof uses the [two-layer example](PositivePermanents/Layers)
and [scalar estimates](PositivePermanents/Rates). It works with suprema
and an infimum. Attainment, the sharper intermediate sumset estimate (4.4)
and the exponential estimate for the two-layer example are outside the
sixteen statements. The formal proof uses $U\le1024/n$ for that example
at large orders.

## Checking the proofs

Use Lean 4.36.0, Mathlib v4.36.0 and Bash in a separate working copy of
this folder. The pinned revisions are in [lean-toolchain](lean-toolchain)
and [lake-manifest.json](lake-manifest.json). With Elan installed and
the usual access to the Mathlib cache, run

```bash
lake exe cache get
bash check.sh
```

The check builds 692 library modules. Allow several hours for a first
build, depending on the machine and cache. This is a planning estimate.
The local audit used existing objects for the supporting libraries.
The proof libraries contain 60,503 source lines, including comments.

| Library | Modules | Lines |
| --- | ---: | ---: |
| NearTransversals | 185 | 17,085 |
| PerfectCovers | 167 | 13,679 |
| SteinerMatchings | 96 | 8,433 |
| ArrayPermanents | 160 | 14,584 |
| PositivePermanents | 84 | 6,722 |

[CompareStatement.lean](scripts/CompareStatement.lean) compares all
sixteen theorem types, the supporting definitions, the structure and
its generated declarations. It checks seven copies of a generated proof
against the single shared version in the exercise file. Only the sixteen
exercise proofs may be replaced.
[PrintAxioms.lean](scripts/PrintAxioms.lean) reads all local declarations,
including private proofs, and checks their dependencies against
`propext`, `Classical.choice` and `Quot.sound`. Lean emits a runtime
definition for one constructor index. The check rejects any reference
to it by a safe declaration.

For an optional second pass with `leanchecker` after the build, run
`bash scripts/kernel_check.sh`. The workflow splits this pass into eight
parts, from `bash scripts/kernel_check.sh --part 1/8` through
`bash scripts/kernel_check.sh --part 8/8`. For one module use
`bash scripts/kernel_check.sh PositivePermanents.Main`.

The [comparator configuration](comparator.json) lists the sixteen targets.
[Formalization metadata](formalization.yaml) describes the scope,
provenance and reviews. The author directed the project. Astra 6.3, used
through Codex, developed the original arguments. Astra 6.3 also developed
the finite correction argument and the noise thresholds, wrote the paper
and formalization and checked references. Separate sessions reviewed
the mathematics and the paper and audited the formal statements.
Claude Opus 5.6 was used for a further literature search, a last check of the
formal statements and small edits. No human expert has reviewed the proofs.

## License

Apache License 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE) for the
origin of the code. Mathlib is a separate dependency.
