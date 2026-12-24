# Counting cyclic Gray codes with a vanishing additive error

This folder contains a formal proof, in Lean 4 with Mathlib, of the following theorem. It is meant to be the folder
`gray-second-order/lean` of <https://github.com/emmavine/asymptotic-combinatorics>.

Let `H_n` be the number of unoriented Hamiltonian cycles of the hypercube `Q_n`, that is, of cyclic binary Gray codes of
length `n`, counted up to the starting word and the direction.

> **Theorem.** There are constants `C` and `n₀` such that for all `n ≥ n₀`
>
> `log n − 1 − C n^(−11/10) ≤ log(H_n) / 2^n ≤ log n − 1 + C log n / n²`.
>
> In particular `H_n^{1/2^n} = n/e + O(n^(−1/10))`.

The article is Emma Vine, *Counting cyclic Gray codes with a vanishing additive error*, DOI: 10.5281/zenodo.25606591.

## What is proved, and what is not

- Both forms of the theorem are proved in Lean, without further hypotheses, exactly as stated in
  [`Challenge.lean`](Challenge.lean).
- The constants `C` and `n₀` are not explicit. The statements say nothing about small `n`, apart from the two tests
  `H 2 = 1` and `H 3 = 6`.
- Lean certifies these statements, not the text of the article, whose intermediate estimates and some arguments differ
  (see below).
- The heuristic remarks of the article and its comparison with earlier work are not formalized.
- The work has not been reviewed by an independent expert.

## The statement

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib, and states `GrayFine.mainTheorem` and
`GrayFine.rootEstimate`. Its two `sorry` are intentional: they are the statements to be proved. The proofs, with the same
names, are reached through [`Solution.lean`](Solution.lean). [`GrayFine/Statement.lean`](GrayFine/Statement.lean) is the
copy of the definitions used by the proof.

- `Fin n → Bool` is the set of words of `n` bits; two words are adjacent in `cube n` when their Hamming distance is one.
- A Hamiltonian cycle is `Walk.IsHamiltonianCycle` of Mathlib, identified with its set of edges, so that neither the
  starting point nor the direction is counted.
- `Real.log` is the natural logarithm, with `Real.log 0 = 0`. The lower bound implies that `H n > 0` for large `n`.

[`comparator.json`](comparator.json) describes the pair `Challenge`/`Solution` for
[Comparator](https://github.com/leanprover/comparator), and [`formalization.yaml`](formalization.yaml) records sources,
authorship, use of AI and review status.

## Differences with the article

- Powers of `log d` are replaced by small powers of `d`, and several intermediate bounds are weaker than in the article.
- In the definition of room, six vertices of the path must be outside `S`; the article uses five of them.
- In the upper bound for the perfect matchings of the cube, the iteration along the walk is replaced by an explicit
  function on paths that satisfies the reverse inequality.
- The upper bound of the theorem is obtained by counting pairs of disjoint perfect matchings.
- In the removal of the edges at `B`, a limit of repeated reroutings is replaced by the inversion of a linear map.
- In the bound on the number of cycles, a weaker trace inequality is used, and the subfamily of long cycles is chosen
  without randomness.
- The paths through the layers are not constructed: the proof works with connected components.
- The joining of the four final layers is proved with a different argument for the merging of the circuits, by parity of
  two-colourings.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statement and the axioms
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`. The expected axioms are the three
standard ones: `propext`, `Classical.choice`, `Quot.sound`. The script also checks that every definition and statement of
`Challenge.lean` is the same in the proved version (`scripts/CompareStatement.lean`).

### Second check by the kernel

`#print axioms` does not reveal a declaration that was added without being examined by the kernel. A stronger check
submits the compiled code to the kernel once more, with the program `leanchecker` that comes with Lean:

```bash
bash scripts/kernel_check.sh                      # all modules, one after the other
bash scripts/kernel_check.sh GrayFine.Main        # one module
```

Do not run `leanchecker GrayFine`: it checks all modules at the same time, which can exhaust the memory. Mathlib is taken
as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `GrayFine/Statement.lean`, `SmallCases.lean` | the same definitions; `H 2 = 1`, `H 3 = 6` |
| `GrayFine/Defs.lean`, `Skeleton.lean`, `Assembly.lean`, `Main.lean` | the objects of the article, the steps of the proof and their assembly |
| `GrayFine/Matchings/` | perfect matchings of the cube and the upper bound |
| `GrayFine/Capacity/` | the lower bound at prescribed degrees |
| `GrayFine/Contacts/`, `Room/` | the contacts, the edges at them, and the openings |
| `GrayFine/Completion/`, `Count/` | the fractional completion and the number of choices in one layer |
| `GrayFine/Cycles/` | the bound on the number of cycles |
| `GrayFine/Gluing/`, `Final/` | joining the layers and the end of the proof |
| `Gray/`, `RS/` | parts of earlier libraries of the author on which the proof builds |

## Origin of the code

- `GrayFine/` was written for this theorem.
- `Gray/` (except `Gray/VdW/`) and `RS/` are reused from earlier projects of the author on Gray codes (`gray-codes`) and on
  the Ruskey–Savage problem (`ruskey-savage`). Only the files needed here were kept; their comments were replaced by short
  headers, and unused declarations were removed from some of them.
- `Gray/VdW/` is **not original**. It is ported, with modifications, from
  [`nimaanari/formalization-beyond-bethe`](https://github.com/nimaanari/formalization-beyond-bethe) (commit `325cda6`,
  copyright (c) 2026 Nima Anari, Apache License 2.0). It contains the inequality of Anari and Oveis Gharan used here. See
  [`NOTICE`](NOTICE).

## Use of AI tools

This work relies heavily on AI systems. The original manuscripts of the article, including the main ideas of the proof,
were produced with Astra 6.3. The formalization of this theorem (`GrayFine/`) and the preparation
of this folder were done with Claude (Anthropic; the models Claude Opus 5.6 and Claude Sonnet 5.6, used through Claude
Code). The parts reused from the project `gray-codes` were produced with Astra 6.3; the parts reused from the project
`ruskey-savage` were produced with Claude and Astra (versions 6.2 and 6.3). The author, Emma Vine, directed the work. No
human expert has reviewed it. The statements above have been checked by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE). The files of `Gray/VdW/`
keep the copyright of their original author; see [`NOTICE`](NOTICE).
