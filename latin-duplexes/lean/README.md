# Every large Latin square has a duplex: on a conjecture of Rodney

[Paper](../article/latin-duplexes.pdf) · [Statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Checks](check.sh)

Emma Vine

A Latin square of order $n$ is an $n\times n$ array of $n$ symbols in which each symbol occurs once in each row and once
in each column. A duplex is a set of cells that meets each row, each column and each symbol exactly twice. A conjecture
attributed to Rodney says that every Latin square of order at least two has a duplex.

**Theorem.** There is an $n_0$ such that every Latin square of order $n\ge n_0$ has a duplex.

Nothing else is assumed about the square. This directory contains a complete proof in Lean 4 with Mathlib.

## Results

| Paper | Statement in `Challenge` | Library |
| --- | --- | --- |
| Theorem 1.1 | `large_latin_square` | `Duplex.Final.main` |
| Theorem 1.1, for rows, columns and symbols in any three finite sets of the same size | `large_latin_table` | deduced in `Solution` |

[Challenge.lean](Challenge.lean) states the results with Mathlib alone, in the namespace `LatinDuplexes`, and begins with small
examples. [Solution.lean](Solution.lean) has the same definitions and deduces the theorems from the library. The second statement
uses no definition of the project.

## What is not proved here

* No numerical value of $n_0$ is given. The constants in the proof come from existence statements.
* Nothing is said about the orders below $n_0$. The conjecture concerns all orders $n\ge2$.
* Two disjoint duplexes are not obtained. The stronger conjectures, that every Latin square splits into duplexes, with one
  transversal when the order is odd, are not proved for large orders either.
* The proof gives no estimate for the number of duplexes.

The formal proof has the same main steps as the paper, but it is not a line by line translation.

## The libraries

[Duplex](Duplex/Final/Main.lean) has 206 modules. [Statement](Duplex/Statement.lean) contains the main statement and
[Definitions](Duplex/Definitions.lean) the objects of the analytic part. [Assembly](Duplex/Final/Assembly.lean) combines
the parts below and fixes the order in which the constants are chosen.

| Step | Directories |
| --- | --- |
| Exponents, thresholds and counting of excluded cells | `Scales` |
| Phases on a dense set of cells, that is, angles on the rows, columns and symbols with small sums on the cells | `Dense` |
| The core of the square, on which at most one direction of small phases remains, and its densities | `Closure`, `Reserve`, `Weights` |
| Lists of phases, lattices and the choice of many centres | `Lattice`, `Plan`, `Selection` |
| Signatures of the letters in a finite group times a torus | `Signature` |
| The patch, a small set of cells that replaces the deleted cells | `PartialSums`, `Patch`, `Exchange`, `Initial` |
| Weights that agree with the integer weight on all phases of the list | `Transfer` |
| Two copies of each letter, signs that exclude repeated cells, and the law on the copies | `Signs`, `Law` |
| The weighted number of perfect matchings of the copies | `Points`, `Words`, `Pairs`, `Gains`, `Localize`, `Compare` |

The other four libraries are partial copies of libraries of this repository. They contain only what is used here.

| Library | Modules | Origin | Use |
| --- | ---: | --- | --- |
| `NearTransversals` | 84 | [near-transversals](../../near-transversals/lean) | contour deformation and expansion into words |
| `PerfectCovers` | 6 | [latin-maximum](../../latin-maximum/lean) | bounds for words, at full degree |
| `SteinerMatchings` | 5 | [steiner-matchings](../../steiner-matchings/lean) | localization of a coefficient |
| `ProperPlex` | 22 | [proper-plexes](../../proper-plexes/lean) | incidences, phases and finite transfer |

Some files have lost declarations that are not used here. Otherwise the copies are unchanged. See [NOTICE](NOTICE). Because of the
common names, these copies cannot be imported together with the full libraries.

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

Allow about two hours on a small machine with the Mathlib cache. This is a planning estimate.

1. [Scan the sources](scripts/check_sources.py) and follow imports from
   `Solution`. All 323 modules must be reachable. Only the separate
   statements in `Challenge` contain the two deliberate `sorry` placeholders.
2. Build the libraries and the two entry points separately. `Challenge`
   imports only Mathlib. The proofs do not import `Challenge`.
3. [Compare the compiled declarations](scripts/CompareStatement.lean).
   The two theorem types and the three definitions must agree.
4. [Check declarations and axioms](scripts/PrintAxioms.lean), including
   private declarations. Both results use exactly `propext`,
   `Classical.choice` and `Quot.sound`. Two helpers that Lean generates
   for execution are not used by any other declaration.

After building, `bash scripts/kernel_check.sh` requests a separate
kernel replay of the libraries and `Solution`, one module at a time.
Use `bash scripts/kernel_check.sh --part 1/4` for the first of four
parts and similarly for the others. [comparator.json](comparator.json)
lists the two statements. [formalization.yaml](formalization.yaml)
records the scope and provenance.

## Authorship and review

The author directed the project. Astra 6.3, used through Codex, developed the proof and its shorter version. Claude Opus 5.6
(Anthropic), used through Claude Code, reviewed it and wrote the Lean code. The reused libraries were written with the help of
AI tools, described in their own directories.

Separate AI sessions reviewed the proof and audited the formal statement. No human expert has reviewed the proof.

## License

The Lean sources and verification tools are licensed under
[Apache 2.0](LICENSE). See [NOTICE](NOTICE) for provenance.
