# Every matching of a high-dimensional hypercube extends to a Hamiltonian cycle

This repository contains a formal proof, in Lean 4 with Mathlib, of the following theorem.

> **Theorem.** There is an integer `n₀` such that for every `n ≥ n₀`, every matching of the hypercube `Q_n` is contained in a
> Hamiltonian cycle of `Q_n`.

It accompanies the article *Every matching of a high-dimensional hypercube extends to a Hamilton cycle*.

## What is proved, and what is not

- The theorem is proved without further hypotheses. It covers every matching: it does not have to be perfect or maximal.
- It is an asymptotic result. The proof gives no explicit value of `n₀`.
- Ruskey and Savage asked the question for all `n ≥ 2`. This repository does not answer it for `n < n₀`.
- The known theorems that the proof uses are taken from Mathlib or proved here, among them Fink's theorem on perfect matchings, the
  edge isoperimetric inequality, the Lovász local lemma, McDiarmid's inequality and Brouwer's fixed point theorem on a simplex.

## The statement

The file to read is [`Audit/Standalone.lean`](Audit/Standalone.lean). It imports only Mathlib. The statement consists of three definitions:

```lean
/-- The hypercube `Q_n`: words of `n` bits, adjacent when they differ in exactly one bit. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) :=
  SimpleGraph.fromRel fun x y => hammingDist x y = 1

/-- Some Hamiltonian cycle of `Q_n` uses every edge of `E`. -/
def LiesOnHamiltonianCycle (n : ℕ) (E : Set (Sym2 (Fin n → Bool))) : Prop :=
  ∃ (u : Fin n → Bool) (p : (hypercube n).Walk u u), p.IsHamiltonianCycle ∧ ∀ e ∈ E, e ∈ p.edges

/-- For all large `n`, every matching of `Q_n` extends to a Hamiltonian cycle. -/
def AsymptoticRuskeySavage : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M : (hypercube n).Subgraph, M.IsMatching →
    LiesOnHamiltonianCycle n M.edgeSet
```

How to read it:

- `Fin n → Bool` is the set of words of `n` bits, and `hammingDist x y` is the number of positions in which `x` and `y` differ.
- `Subgraph.IsMatching` is the notion of Mathlib: every vertex of the subgraph `M` has exactly one neighbor in `M`. The vertices outside `M`
  are the uncovered ones. `Audit/Completeness.lean` proves that every set of pairwise disjoint edges is the edge set of such a subgraph.
- `Walk.IsHamiltonianCycle` is the notion of Mathlib: a closed walk without repeated edges or vertices that visits every vertex. The same file
  proves that it has length `2^n` and visits every vertex exactly once.
- `n₀` is chosen before `n` and `M`.

`Audit/Equivalence.lean` contains the theorem:

```lean
theorem asymptoticRuskeySavage : AsymptoticRuskeySavage
```

Inside the proof, a matching is a finite set of edges, and the statement is called `Combined.AsymptoticRS`. The equivalence of the two forms
is `RSAudit.asymptoticRS_iff_standalone`.

## Palomar registry files

[`Challenge.lean`](Challenge.lean) states the theorem with Mathlib only; [`Solution.lean`](Solution.lean) gives the proof under the same
names. [`comparator.json`](comparator.json) lists the compared declarations for
[Comparator](https://github.com/leanprover/comparator), and [`formalization.yaml`](formalization.yaml) records sources, authorship,
use of AI and review status. The `sorry` in `Challenge.lean` is intentional: it is the statement to be proved.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager), git (Lake uses it to download Mathlib), and about 15 GB of
disk space. The versions are fixed by `lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in the folder of this repository:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the axioms and the statement
```

On Windows, run `check.sh` in Git Bash. The single steps are:

```bash
lake build                                 # the proof and the statement with Mathlib only
lake build Tests                           # the examples
lake env lean scripts/PrintAxioms.lean     # axioms, equivalence, scan of all declarations
```

`check.sh` has to end with `== All checks passed`. The expected axioms are the three standard ones:

```
'RSAudit.asymptoticRuskeySavage' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Second check by the kernel

The list of axioms alone is not a complete check. `#print axioms` reports the axioms that a proof uses, but it does not reveal a
declaration that was added to the compiled code without being examined by the kernel, for example with the option
`debug.skipKernelTC`. `check.sh` searches the sources for this option. A stronger check is to submit the compiled code to the kernel once
more, with the program `leanchecker` that comes with Lean:

```bash
bash scripts/kernel_check.sh                       # all modules, one after the other
bash scripts/kernel_check.sh RuskeySavage.Main     # one module
```

The script has to end with `== The kernel accepted all 311 modules`. It runs `lake env leanchecker <module>` for one module after the other.

**Do not run `leanchecker RuskeySavage`.** `leanchecker` checks all modules whose names begin with the given name at the same time. This
command would start about 290 checks in parallel, which can exhaust the memory. The script leaves out the four modules `RuskeySavage`,
`RuskeySavage.Foundations`, `Audit` and `Tests`, which contain only imports.

For each module, the other modules and Mathlib are taken as compiled. The script checks all modules of this repository, but not
those of Mathlib.

### Time and memory

Measured on a laptop with an Intel Core Ultra 7 258V (8 threads) and 32 GB of memory, under Windows 11, with Mathlib already compiled:

| Step | Time | Memory |
|---|---|---|
| `check.sh`, 3 threads (`LEAN_NUM_THREADS=3`) | 35 minutes | up to 11 GB, at most 3.7 GB for one process |
| `check.sh`, 2 threads (`LEAN_NUM_THREADS=2`) | 49 minutes | not measured |
| `scripts/kernel_check.sh` | 88 minutes, 17 seconds for a module on average, 33 seconds at most | 2.6 GB at most, in a sample of modules |

The compiled files take 2.6 GB for this repository, 7.3 GB for Mathlib and the packages it uses, and 3.4 GB for Lean. The time for the download
of Mathlib comes in addition. If memory is short, limit the number of parallel processes, for example with
`LEAN_NUM_THREADS=2 bash check.sh`.

### Continuous integration

`.github/workflows/ruskey-savage.yml`, at the root of the repository, runs `check.sh` on GitHub, and `scripts/kernel_check.sh` on request. It has not been tested yet.

## Contents

| Folder | Contents |
|---|---|
| `Audit/` | the statement with Mathlib only, and its proof from the main theorem |
| `RuskeySavage/Statement.lean`, `RuskeySavage/Main.lean` | the statement used in the proof, and the main theorem |
| `RuskeySavage/Statements/` | the statements of the main steps, as definitions |
| `RuskeySavage/Foundations/` | matchings, linear forests and Hamiltonian cycles as sets of edges; the known theorems |
| `RuskeySavage/Basic/` | regions of the cube, weights, finite laws, parameters |
| `RuskeySavage/Cases/` | the three cases |
| `RuskeySavage/Tools/` | Poincaré inequalities, dispersion, simultaneous tests, the choice theorem, rounding |
| `RuskeySavage/Reserve/`, `Ordering/`, `Grid/` | the reserve, the ordering of the vertices, the rounding to a grid |
| `RuskeySavage/Selection/` | the random selection of edges, and the control of the lists (`Lists/`) |
| `RuskeySavage/Flow/`, `Paths/`, `Crossing/` | from the selection to disjoint paths with prescribed types of ends |
| `RuskeySavage/Levels/`, `Circuits/`, `Landmarks/`, `Merging/` | joining the paths to one Hamiltonian cycle |
| `RuskeySavage/NearlyFull/` | the case of a direction with very few free edges |
| `RuskeySavage/Assembly/` | the main theorem from the steps |
| `Tests/` | examples: the hypotheses of the intermediate statements can be satisfied |

[`ARTICLE.md`](ARTICLE.md) relates the sections and statements of the article to the files and names. It is the only file that contains numbers
of the article.

Most names are in the namespace `Combined`, those of the foundations in `RuskeySavage` and `Gray3`. The namespaces do not follow the folders.

The main steps are written as definitions of type `Prop`, such as `StepGrid`, and then proved as theorems with the same name in lower case,
such as `stepGrid : StepGrid`. `RuskeySavage/Main.lean` puts these theorems together. No hypothesis remains.

## Use of AI tools

This work relies heavily on AI systems: Claude (Anthropic; mainly the models Opus 5.6 and Sonnet 5.6, used through Claude Code) and
Astra (versions 6.2 and 6.3). They contributed to the search for the proof, including its main ideas, to the writing of the article, and to the entire Lean
formalization. The author directed the work. The written proof has not been reviewed by an independent expert. The main theorem has been
checked by the Lean kernel.

## License

This repository is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
