# Proper plexes in Latin squares and Steiner triple systems

[Paper](../article/proper-plexes.pdf) · [Statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Verification script](check.sh)

Emma Vine

Every sufficiently large Latin square splits into two proper plexes.
A plex is a set of cells meeting every row, column and symbol the same
number of times. The development proves existence and counts such sets
for all admissible degrees in a fixed central interval. It also treats
Steiner triple systems and ordered partitions into several plexes.

## Results

Fix $0<\alpha<1/2$. Write $\rho=n$ for a Latin square of order $n$
and $\rho=(n-1)/2$ for a Steiner triple system on $n$ points. For
all sufficiently large $n$, every integer $k$ in
$[\alpha\rho,(1-\alpha)\rho]$ is guaranteed in the following cases.

| Object | Admissibility | Cells counted by $N$ |
|---|---|---:|
| Latin square of odd order | All such $k$ | $n^2$ |
| Latin square of even order | $k$ even | $n^2$ |
| Steiner triple system | $3\mid kn$ | $n(n-1)/6$ |

For a Steiner system a plex is a subset of blocks meeting each point
exactly $k$ times. The cyclic Latin square of even order has no odd plex.
This establishes sharpness for a guarantee over all squares of that order.
Individual squares can admit other degrees. The divisibility condition
for Steiner systems is necessary in every instance.

For ordered partitions, fix $\alpha>0$ and $m\ge2$. The admissible sizes
$k_i$ must sum to $\rho$, each must be at least $\alpha\rho$, and at least
one must be at least $(1/3+\alpha)\rho$. The parts are indexed, including
parts of equal size. The size hypotheses themselves force $m\alpha\le2/3$.

Let $H=-\sum_i p_i\log p_i$ for $p_i=k_i/\rho$. For a single plex use
the two proportions $k/\rho$ and $1-k/\rho$. In both cases the number $A$
of solutions satisfies

$$
\exp\!\left(HN-\frac{Cn^2}{(\log n)^3}\right)\le A\le \exp(HN).
$$

The constant and the order threshold are uniform in the object and the
admissible degrees. They can depend on $\alpha$ and, for partitions, on
$m$. This gives the leading exponential rate. It does not give a relative
error tending to zero in the count itself.

A zero-sum $3$-flow assigns a weight from $\{-2,-1,1,2\}$ to each block,
with the weights through each point summing to zero in the integers.
For every $\varepsilon>0$, all sufficiently large Steiner triple systems
with $b$ blocks admit such a flow. Their number lies between
$\exp((\log 4-\varepsilon)b)$ and $4^b$, uniformly in the system.
The [conjecture](https://arxiv.org/abs/2101.00867) asks for existence
at every admissible order greater than seven. Small orders remain outside
the asymptotic result.

## Finding a statement

All names are in `ProperPlex`. The definitions are in
[Statement](ProperPlex/Statement.lean) and
[Rate.Statement](ProperPlex/Rate/Statement.lean). A colouring selects one
label for each cell. Its fibres give disjoint plexes covering all the cells.
The individual count uses subsets directly. A binary colouring is determined
by its first fibre.

| Declaration | Mathematical content | Source |
|---|---|---|
| `dense_plexes` | Theorem 1.1, existence and uniform count | [Main](ProperPlex/Main.lean) |
| `proper_plexes` | Corollary 1.2, two complementary proper plexes | [Main](ProperPlex/Main.lean) |
| `ordered_partitions` | Theorem 1.3, existence and uniform count | [Main](ProperPlex/Main.lean) |
| `dense_rate`, `ordered_rate` | Both bounds of (7.2) | [Main](ProperPlex/Main.lean) |
| `cyclic_no_odd`, `latin_obstruction` | Explicit cyclic witness and general obstruction | [Cyclic](ProperPlex/Targets/Cyclic.lean) |
| `steiner_obstruction` | Block count and divisibility | [Incidence](ProperPlex/Targets/Incidence.lean) |
| `ordered_existence`, `dense_existence` | Thresholds independent of an error parameter | [Existence](ProperPlex/Final/Existence.lean) |
| `odd_split` | Degrees $(n-1)/2$ and $(n+1)/2$ at odd order | [Existence](ProperPlex/Final/Existence.lean) |
| `zero_sum_flows` | Corollary 1.4, existence and counting bounds | [Conclusion](ProperPlex/Flows/Conclusion.lean) |

No numerical threshold is asserted. The lower bound 9 on a threshold
in the code is a convenience for the proof. It does not assert that
the result holds from order 9 onwards. Likewise the lower bound of 37
in the flow statement serves only to justify rounding the degrees. No general result is given for
sublinear degrees, in particular the duplex problem for Latin squares
or degree three in every sufficiently large Steiner system. The need
for a large part in the partition theorem is open.

## Reading the proof

The paper gives a self-contained argument using an integral on a torus
and Gaussian estimates. The formal proof reaches the same conclusions
by finite Fourier analysis. No continuous transference or Gaussian
estimate from the paper is assumed in the formal statements.

1. `Targets`, `Arithmetic`, `LatinParity` and `SteinerArithmetic` establish
   the incidence identities and divisibility conditions.
2. `Phases` separates the relevant classes. `Choice` and `Selection` use
   [finite character orthogonality](ProperPlex/Choice/Transfer.lean) to
   correct the evaluations of the cell weights while preserving all star sums.
   `Probabilities` and `Colors` give a single law for all colours.
3. `Fourier` inverts on a grid of modulus $3n^{100}>\rho$. Equality of
   degrees modulo the grid modulus implies equality as integers.
   `Classes` and `GridBox` organise the sum into translated boxes.
4. `Covariance`, `Rows`, `Diagonal` and `Stein` handle the fluctuations
   on a box. Small translations with boundary control give the moment
   identities used to prove [positivity](ProperPlex/Stein/Positivity.lean).
   `Tails` and `Assembly` bound what remains outside the central boxes.
5. `Counting` and `Rate` convert the probability bound into counts.
   [Final.Closure](ProperPlex/Final/Closure.lean) combines the estimates.
6. [Flows](ProperPlex/Flows/Encoding.lean) embeds a product of two families
   of plexes in the set of flows. The two sets of blocks may intersect.

The proof library comprises 256 modules and 20,005 lines, excluding the
two entry points and the check scripts. Mathlib is the only external
library imported by the proof modules.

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

The script performs four checks.

1. [Scan the sources](scripts/check_sources.py) and follow imports from
   `Solution`. The twelve deliberate `sorry` placeholders are confined to
   the theorem statements in `Challenge`, which imports Mathlib alone.
2. Build the library and both entry points. The proof never imports
   `Challenge`. Its twelve expected warnings belong to the separate statement file.
3. [Compare the compiled declarations](scripts/CompareStatement.lean).
   The twelve types and all 38 supporting definitions must agree. Lean generates
   a proof of the constraint on the numeral 2. Splitting the definitions
   across files gives this proof two names. The script checks the types and
   bodies of the proofs before identifying these names in one definition.
4. [Inspect the axioms and private declarations](scripts/PrintAxioms.lean).
   All twelve results depend on exactly `propext`, `Classical.choice` and
   `Quot.sound`. The check rejects local axioms, unsafe declarations,
   opaque declarations and unresolved proofs.

After building, `bash scripts/kernel_check.sh` requests an optional second
kernel pass, one proof module at a time. For a quarter of the modules use
`bash scripts/kernel_check.sh --part 1/4`, and similarly for 2, 3 and 4.
The second pass is separate from the checks above.
[comparator.json](comparator.json) lists the twelve statements for Comparator.
[formalization.yaml](formalization.yaml) records the scope and provenance.

## Background and review

The question about a proper plex appears immediately after Theorem 4.3
of [Egan and Wanless](https://doi.org/10.1016/j.jspi.2010.06.020)
and in an equivalent form in [Pula, Section 3](https://arxiv.org/abs/1008.0176).
The paper discusses the earlier results for typical squares, typical
Steiner systems and group tables.

The author directed the project. Claude Opus 5.6 (Anthropic) found the
proof of the main theorems, wrote the first draft and checked references.
Separate sessions of that model reviewed the mathematics. Astra 6.3, used
through Codex, supplied the application to zero-sum flows, developed the
finite argument, wrote the Lean proofs, revised the manuscript and checked
references. Independent AI sessions reviewed the arguments and manuscript and
audited the formal statements. No human expert has reviewed the proofs.

## License

The Lean sources and verification tools are licensed under
[Apache 2.0](LICENSE). See [NOTICE](NOTICE) for provenance.
