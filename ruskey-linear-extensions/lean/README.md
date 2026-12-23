# Hamiltonian cycles in the graph of the linear extensions of a poset

This folder contains a formal proof, in Lean 4 with Mathlib, of the main theorems of the article by Emma Vine, *Gray codes for the linear extensions of posets of large width* ([doi:10.5281/zenodo.25579813](https://doi.org/10.5281/zenodo.25579813)). It is the folder
`ruskey-linear-extensions/lean` of <https://github.com/emmavine/asymptotic-combinatorics>; the article is in
`ruskey-linear-extensions/article`.

Let `P` be a finite partially ordered set with `n` elements. Its linear extensions are the vertices of a graph `G(P)`; two of
them are adjacent if they differ by the exchange of two consecutive entries. A *jump* of a linear extension is a pair of
consecutive entries which are incomparable. The *parity gap* of `P` is the difference between the numbers of even and odd
linear extensions, in absolute value.

> **Theorem.** Fix `a > 0`. Let `n` be large in terms of `a`, and suppose that every linear extension of `P` has at least
> `n^a` jumps.
>
> 1. `G(P)` has a Hamiltonian cycle if and only if the parity gap is `0`, and a Hamiltonian path if and only if the parity
>    gap is at most `1`.
> 2. The same holds if, instead of the hypothesis on the jumps, `P` has an antichain with at least `n^a` elements.
> 3. If the parity gap is `0`, the number `h` of Hamiltonian cycles satisfies `|log h − ∑ₓ (log δ(x) − 1)| ≤ ε(n) N`, where
>    `N` is the number of linear extensions, `δ(x)` is the number of jumps of `x`, and `ε(n) → 0`.
> 4. If the parity gap is `0`, there is a random oriented Hamiltonian cycle which goes from `x` to `y`, for all adjacent `x`
>    and `y`, with probability `(1 + O(n^(-a))) (1/δ(x) + 1/δ(y)) / 2`.

The threshold, the sequence `ε` and the constant in `O` depend only on `a`. No hypothesis is assumed.

The results are asymptotic, and no explicit threshold is given. Ruskey's conjecture on balanced posets remains open in general.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib, and states four theorems.

| Name | Statement | Article |
|---|---|---|
| `Ruskey.hamiltonicity` | `HamiltonicityTheorem` | Theorem 1.1 |
| `Ruskey.width` | `WidthCorollary` | Corollary 1.2 |
| `Ruskey.counting` | `CountingTheorem` | Theorem 1.3 |
| `Ruskey.law` | `LawTheorem` | Theorem 1.4 |

Its four `sorry` are intentional: they are the statements to be proved. The proofs, with the same names, are reached through
[`Solution.lean`](Solution.lean). [`comparator.json`](comparator.json) describes this pair for
[Comparator](https://github.com/leanprover/comparator). [`formalization.yaml`](formalization.yaml) records sources, authorship,
use of AI and review status.

Some conventions deserve attention.

- `a` is any positive real number. For `a ≥ 1` the hypothesis on the jumps cannot hold, since there are at most `n − 1` jumps.
- The elements of the posets form a type in `Type`. This is no restriction, since every finite poset is isomorphic to such a one.
- `hamCycles` counts Hamiltonian cycles as sets of edges, without orientation or starting point.
- In Mathlib, a graph with a single vertex is Hamiltonian by convention. This does not matter here: the hypotheses exclude it for
  large `n`.
- `parityGap` uses an arbitrary labelling of the elements. `Ruskey.parityGap_eq` proves that its value does not depend on it.

Tests of the definitions, proved in [`Ruskey/Tests.lean`](Ruskey/Tests.lean):

- `anti_jumps`, `anti_gap`, `anti_hamiltonian`: for an antichain with `k ≥ 2` elements, every linear extension has `k − 1` jumps and
  the parity gap is `0`. So the hypotheses can be satisfied, and the graph of all permutations is Hamiltonian for large `k`.
- `chain_jumps`, `chain_gap`: a chain has no jump, and its parity gap is `1`.
- `P4_gap`, `P4_not_hamiltonian`: the poset with four elements and one relation has parity gap `0` and no Hamiltonian cycle. So
  some hypothesis on the jumps or on the size is needed.

## What is proved, and what is not

Proved in Lean: the theorem above, exactly as stated in `Challenge.lean`.

**Not** formalized, although it appears in the article:

- Corollary 1.6 (standard Young tableaux of rectangular shape) and the criterion of balance which it quotes;
- Corollary 1.7 (almost all labelled posets) and the theorem of Kleitman and Rothschild which it quotes;
- Corollary 1.8 (alternating permutations and permutations with a given signature);
- the Hamiltonian path of Example 1.5, and the posets of this example with more than four elements;
- the relation with Ruskey's conjecture.

The proof in the article follows the formal one. Some details differ, for instance the bound on the local norm of the matrix in
the case of parity gap `1`; see the section on the formalization in the article.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`. The expected axioms are the three
standard ones: `propext`, `Classical.choice`, `Quot.sound`. The script also checks that every definition and statement of
`Challenge.lean` is the same in the proved version (`scripts/CompareStatement.lean`). Comparator does this independently.

### Second check by the kernel

`#print axioms` does not reveal a declaration that was added without being examined by the kernel. `check.sh` searches the
sources for the option that allows this. A stronger check submits the compiled code to the kernel once more, with the
program `leanchecker` that comes with Lean. The 186 modules of this folder have been accepted by it, one at a
time (about one hour in all).

```bash
bash scripts/kernel_check.sh                  # all modules, one after the other
bash scripts/kernel_check.sh Ruskey.Main      # one module
```

Do not run `leanchecker Ruskey`: it checks all modules at the same time, which can exhaust the memory. Mathlib is taken as
compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Ruskey/Statement.lean` | the same definitions and statements, used by the proof |
| `Ruskey/Local.lean`, `Poisson.lean`, `Weights.lean` | commuting involutions, balancing of the weights, Poisson equation, exact weights |
| `Ruskey/Ext.lean`, `LinSys.lean` | linear extensions as such a system; contraction of the random walk |
| `Ruskey/LocalNorm.lean`, `Admissible.lean`, `TwoCases.lean` | the hypotheses of the realization theorem, for parity gap `0` and `1` |
| `Ruskey/Paths.lean`, `Main.lean` | parity conditions; the theorems on cycles, paths and the random cycle |
| `Ruskey/Bregman.lean`, `Orientations.lean`, `Count.lean` | Brégman's inequality; the number of Hamiltonian cycles |
| `Ruskey/Tests.lean` | tests of the definitions |
| `ArcMarginals/` | the realization theorem for doubly stochastic matrices |

## Origin of the code

- `ArcMarginals/` and `ArcMarginals.lean` are an **unmodified copy** of the library in `arc-marginals/lean` of this repository, which
  accompanies *Prescribing the arc marginals of a random Hamilton cycle*
  ([doi:10.5281/zenodo.25555561](https://doi.org/10.5281/zenodo.25555561)). With the copy, this folder can be checked alone. In a
  clone of the repository, `diff -r ArcMarginals ../../arc-marginals/lean/ArcMarginals` shows no difference.
- `ArcMarginals/VdW/` is **not original**. It is ported, with modifications, from
  [`nimaanari/formalization-beyond-bethe`](https://github.com/nimaanari/formalization-beyond-bethe) (commit `325cda6`,
  copyright (c) 2026 Nima Anari, Apache License 2.0). See [`NOTICE`](NOTICE).
- The files of `Ruskey/` were written for this project, on top of Mathlib. `Ruskey/Bregman.lean` is a version of a file of
  `gray-codes/lean` in this repository.

## Use of AI tools

This work relies heavily on AI systems: Claude Opus 5.6 and Claude Sonnet 5.6 (Anthropic), used through Claude Code. They contributed
to the search for the proof, including its main ideas, to the writing of the article, and to the Lean formalization. The library
`ArcMarginals` was prepared with Claude and with Astra (versions 6.2 and 6.3). The author directed the work. No human expert has
reviewed it. The statements above have been checked by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The files of `ArcMarginals/VdW/` keep
the copyright of their original author; see [`NOTICE`](NOTICE).
