# Splitting Latin squares and Steiner triple systems into plexes of prescribed sizes

[Paper](../article/latin-splittings.pdf) · [Statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Checks](check.sh)

Emma Vine

A $k$-plex in a Latin square is a set of cells that meets each row, each
column and each symbol exactly $k$ times. Every sufficiently large Latin
square of order divisible by 8 splits into four $n/4$-plexes. More generally,
fix the number $m\ge2$ of parts and a lower bound $\alpha>0$ for their
proportions. Every sufficiently large Latin square splits into plexes of any
given sizes $k_1,\dots,k_m\ge\alpha n$ with sum $n$, provided that they are
all even when $n$ is even. The same holds for Steiner triple systems under the
necessary divisibility condition. The number of these partitions is determined
up to a factor $\exp(\varepsilon N)$, where $N$ is the number of cells or blocks.

## Results

Write $\rho=n$ for a Latin square of order $n$ and $\rho=(n-1)/2$ for a
Steiner triple system on $n$ points. Let $k_1,\dots,k_m\ge\alpha\rho$ be
integers with sum $\rho$.

| Object | Condition on every size $k=k_i$ | $N$ |
| --- | --- | ---: |
| Latin square of odd order | none | $n^2$ |
| Latin square of even order | $k$ even | $n^2$ |
| Steiner triple system | $3\mid kn$ | $n(n-1)/6$ |

For every $\varepsilon>0$ there is an $n_0$, depending only on $\alpha$, $m$
and $\varepsilon$, such that for $n\ge n_0$ a partition exists and the number of
ordered partitions lies between $\exp((H-\varepsilon)N)$ and
$\exp((H+\varepsilon)N)$. Here $H=-\sum_i(k_i/\rho)\log(k_i/\rho)$. The parts
are labelled, even if their sizes are equal. The same $n_0$ serves for every
square, every system and all sizes. Taking $\varepsilon=1$ gives a threshold for
existence that depends only on $\alpha$ and $m$.

[Challenge.lean](Challenge.lean) states the results with Mathlib alone, in the
namespace `LatinSplittings`. [Solution.lean](Solution.lean) has the same
definitions and deduces the theorems from the library.

| Paper | Statement in `Challenge` | Library |
| --- | --- | --- |
| Theorem 1.2 | `ordered_splittings` | `Splitting.ordered_splittings_all` |
| Corollary 1.1 | `four_quarters` | `Splitting.four_quarters_all` |
| Corollary 1.1, with rows, columns and symbols | `four_quarters_explicit` | `Splitting.four_quarters_explicit` |
| Colouring of order 8 in the introduction | `cyclic_eight` | `Splitting.cyclic_eight` |

## What is not proved here

* No numerical value of $n_0$ is given.
* The error $Cn^2/(\log n)^3$ in the exponent, mentioned in the last section
  of the paper, is not formalized for these partitions.
* The number of parts is fixed and each part has positive proportion.
* Sizes that do not satisfy the conditions above are not discussed. The library
  contains the theorem that the addition table of even order has no plex of odd size.
* The formal proof has the same main steps as the paper, but it is not a
  line by line translation. The section on formal verification in the paper
  lists the differences.

## The libraries

[Splitting](Splitting/Main.lean) has 151 modules.

1. [Statement](Splitting/Statement.lean) contains the main statement and compares it
   with the earlier theorem, in which one part had to be large.
2. [Relations](Splitting/Relations.lean) states the inequality for one integral
   relation and defines the balanced weight. [Steiner](Splitting/Steiner.lean) and
   [Latin](Splitting/Latin.lean) prove the inequality for the two structures. The
   directory `Crossing` treats Latin squares.
3. [Duality](Splitting/Duality.lean) deduces that the balanced weight exists, by
   separation of convex sets.
4. [Law](Splitting/Law.lean) turns the weight into probabilities for all colours.
5. `Port` contains the finite Fourier analysis that gives partitions from these
   probabilities. [Skeleton](Splitting/Skeleton.lean) and
   [Main](Splitting/Main.lean) combine the steps.

[ProperPlex](ProperPlex/Statement.lean) has 125 modules. It is a partial copy of the
library in the directory [proper-plexes](../../proper-plexes/lean) of this
repository, with unchanged files. `Splitting/Port` is a mechanical adaptation of 117
further modules of that library. Apart from names, 106 are unchanged, 7 differ in at
most three lines, and 4 short ones were rewritten. `Splitting/SteinerShape` adapts 8
modules in the same way. Each adapted file names its source. See [NOTICE](NOTICE).

Some adapted modules declare the same names as their sources, so they cannot be imported
together with the full library of `proper-plexes`.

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

Allow several hours on a small machine with the Mathlib cache. This is a
planning estimate.

1. [Scan the sources](scripts/check_sources.py) and follow imports from
   `Solution`. All 276 modules must be reachable. Only the separate
   statements in `Challenge` contain the four deliberate `sorry` placeholders.
2. Build the libraries and the two entry points separately. `Challenge`
   imports only Mathlib. The proofs do not import `Challenge`.
3. [Compare the compiled declarations](scripts/CompareStatement.lean).
   The four theorem types, ten definitions and two generated auxiliary
   proofs must agree.
4. [Check declarations and axioms](scripts/PrintAxioms.lean), including
   private declarations. The four results use exactly `propext`,
   `Classical.choice` and `Quot.sound`.

After building, `bash scripts/kernel_check.sh` requests a separate
kernel replay of the libraries and `Solution`, one module at a time.
Use `bash scripts/kernel_check.sh --part 1/3` for the first of three
parts and similarly for the others. [comparator.json](comparator.json)
lists the four statements. [formalization.yaml](formalization.yaml)
records the scope and provenance.

## Authorship and review

The author directed the project.

Claude Opus 5.6 (Anthropic), used through Claude Code, found the proof and wrote the Lean code in Splitting. The reused ProperPlex library was written by Astra 6.3, used through Codex.

Separate AI sessions reviewed the article and audited the formal statements. No human expert has reviewed the proofs.

## License

The Lean sources and verification tools are licensed under
[Apache 2.0](LICENSE). See [NOTICE](NOTICE) for provenance.
