# The number of Hamiltonian cycles of the hypercube

This repository contains a formal proof, in Lean 4 with Mathlib, of the following theorem. Let `H_n` be the number of
unoriented Hamiltonian cycles of the hypercube `Q_n`, that is, of cyclic binary Gray codes of length `n`, counted up to the
starting word and the direction.

> **Theorem.** There are a constant `K` and an integer `n₀` such that for every `n ≥ n₀`
>
> `| log(H_n) / 2^n − (log n − 1) | ≤ K · log n / n`.

Consequently `H_n^{1/2^n} = n/e + O(log n)`, and `H_n^{1/2^n} ~ n/e`.

## What it means

There are `2^n` vertices, and each has `n` neighbors. The theorem says that the number of Hamiltonian cycles is, per vertex,
about `n/e`. In Problem P12 of T. Mütze, *Combinatorial Gray codes — an updated survey* (Electronic Journal of Combinatorics,
Dynamic Survey DS26, [arXiv:2202.01280](https://arxiv.org/abs/2202.01280)), which asks for the constant `λ` in
`H_n^{1/2^n} = (λ + o(1)) n/e`, this corresponds to `λ = 1`.

## What is proved, and what is not

- The theorem is proved without further hypotheses.
- It is an asymptotic result: the proof gives no explicit value of `K` or `n₀`. It says nothing about small `n`, apart from the
  two tests `H 2 = 1` and `H 3 = 6`.
- It concerns the leading behaviour of `log H_n` only. It does not estimate `H_n` up to a constant factor.
- The two classical permanent bounds used in the proof, Brégman's bound and a weak form of the van der Waerden bound, are
  proved in this repository.
- The article is [`../article/gray-codes.pdf`](../article/gray-codes.pdf). Only its Theorem 1 (the total number of cycles) is
  formalized here. Its Theorem 2 (cycles with a prescribed spectrum) is **not** formalized.
- The work has not been reviewed by an independent expert.

## The statement

The file to read is [`Audit/Statement.lean`](Audit/Statement.lean). It imports only Mathlib.

```lean
/-- The hypercube `Q_n`: words of `n` bits, adjacent when they differ in exactly one bit. -/
def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  ...

/-- The edge sets of the Hamiltonian cycles of `G`. -/
def hamCycleEdgeSets {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {E | ∃ a : V, ∃ p : G.Walk a a, p.IsHamiltonianCycle ∧ p.edges.toFinset = E}

noncomputable def H (n : ℕ) : ℕ := (hamCycleEdgeSets (cube n)).ncard

def MainTheorem : Prop :=
  ∃ K : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    |Real.log (H n) / 2 ^ n - (Real.log n - 1)| ≤ K * Real.log n / n
```

The same file states `RootEstimate` (`H_n^{1/2^n} − n/e = O(log n)`) and `RootLimit`.

How to read it:

- `Fin n → Bool` is the set of words of `n` bits, and `hammingDist x y` is the number of positions in which `x` and `y` differ.
- `Walk.IsHamiltonianCycle` is the notion of Mathlib: a closed walk without repeated edges or vertices that visits every vertex.
- A cycle is identified with its set of edges, so the starting point and the direction are not counted.
- `Real.log` is the natural logarithm, with `Real.log 0 = 0`. The theorem therefore also implies that `H_n > 0` for large `n`.
- `K` and `n₀` are chosen before `n`.

`Audit/Equivalence.lean` proves `mainTheorem : MainTheorem`, `rootEstimate` and `rootLimit`. It also proves that this `H n` is
the number used in the proof, where cycles are written as lists of vertices. `Audit/SmallCases.lean` proves `H 2 = 1` and
`H 3 = 6` as tests of the definition.

## Palomar registry files

[`Challenge.lean`](Challenge.lean) states the three statements with Mathlib only; [`Solution.lean`](Solution.lean) gives the proofs under the same
names. [`comparator.json`](comparator.json) lists the compared declarations for
[Comparator](https://github.com/leanprover/comparator), and [`formalization.yaml`](formalization.yaml) records sources, authorship,
use of AI and review status. The `sorry` in `Challenge.lean` is intentional: it is the statement to be proved.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in the folder of this repository:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the axioms and the statement
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`. The expected axioms are the three standard
ones:

```
'Statement.mainTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Second check by the kernel

`#print axioms` reports the axioms that a proof uses, but it does not reveal a declaration that was added without being examined
by the kernel. `check.sh` searches the sources for the option that allows this. A stronger check is to submit the compiled code
to the kernel once more, with the program `leanchecker` that comes with Lean:

```bash
bash scripts/kernel_check.sh                    # all modules, one after the other
bash scripts/kernel_check.sh GrayCodes.Root     # one module
```

**Do not run `leanchecker GrayCodes`.** It checks all modules whose names begin with the given name at the same time, which can
exhaust the memory. The script leaves out `GrayCodes` and `Audit`, which contain only imports. Mathlib is taken as compiled.

### Continuous integration

`.github/workflows/gray-codes.yml`, at the root of the repository, runs `check.sh` on GitHub, and `scripts/kernel_check.sh` on
request. It has not been tested yet.

## Contents

| File | Contents |
|---|---|
| `Audit/Statement.lean` | the statements, with Mathlib only |
| `Audit/Equivalence.lean`, `Audit/SmallCases.lean` | their proofs from the main theorem; `H 2 = 1`, `H 3 = 6` |
| `GrayCodes/Definitions.lean` | hypercube, allowed permutations, the two permanent bounds as statements |
| `GrayCodes/PermutationInjectivity.lean` | opening the cycles of a permutation loses no information inside a class |
| `GrayCodes/CycleLists.lean`, `Splicing.lean`, `LadderCycle.lean`, `ProductBound.lean` | joining path covers in many layers into one Hamiltonian cycle |
| `GrayCodes/PermutationClasses.lean`, `Hypercube.lean` | counting by classes; facts on the hypercube, upper bound |
| `GrayCodes/CycleCountBound.lean` | an allowed permutation of `Q_d` has few cycles on average |
| `GrayCodes/Asymptotics.lean`, `ConditionalTheorem.lean` | from the finite inequalities to the theorem |
| `GrayCodes/Bregman.lean` | proof of Brégman's bound, by Schrijver's induction |
| `GrayCodes/VanDerWaerden.lean`, `GrayCodes/VdW/` | proof of `per A ≥ (d/e)^n`, from Gurvits's Bethe lower bound |
| `GrayCodes/MainTheorem.lean`, `GrayCodes/Root.lean` | the theorem without hypotheses, and the form with the root |

## Origin of the code

- `GrayCodes/VdW/` is **not original**. It is ported, with modifications, from
  [`nimaanari/formalization-beyond-bethe`](https://github.com/nimaanari/formalization-beyond-bethe) (commit `325cda6`,
  copyright (c) 2026 Nima Anari, Apache License 2.0). See [`NOTICE`](NOTICE).
- `GrayCodes/Bregman.lean` formalizes a known argument (Schrijver, 1978). It was written for this project directly on top of
  Mathlib, not ported from another formalization.
- The other files were written for this project.

## Use of AI tools

This work relies heavily on AI systems. Astra 6.3 contributed to the search for the proofs, including their main ideas, and to
the Lean formalization, apart from the files adapted from `formalization-beyond-bethe` (see [`NOTICE`](NOTICE)). Claude
(Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code) was then used to prepare this repository:
translation of the comments, renaming, the standalone statement and the checks. The author directed the work. Theorem 1 has been
checked by the Lean kernel.

## License

This repository is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The files of `GrayCodes/VdW/` keep the
copyright of their original author; see [`NOTICE`](NOTICE).
