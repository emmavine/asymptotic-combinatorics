# The entropy of long ribbon tilings

This folder contains a formal proof, in Lean 4 with Mathlib, of the asymptotic value of the entropy per tile of the
tilings by long ribbons. It is the folder `ribbon-tilings` of
<https://github.com/emmavine/asymptotic-combinatorics>.

The article is Emma Vine, *The entropy of long ribbon tilings in rectangles and in arbitrary regions*,
[doi:10.5281/zenodo.25558896](https://doi.org/10.5281/zenodo.25558896).

A *region* is any finite set of cells of the square lattice; holes and several connected components are allowed. An
*`n`-ribbon* is the set of cells of a walk with `n` cells whose steps go right or up. For `n = 2` these are the dominoes.
If a region `R` has `T_n(R)` tilings by `n`-ribbons, its *entropy per tile* is `log₂ T_n(R) / (|R| / n)`.
`τ_n` is the supremum of the entropy per tile over all nonempty tileable regions, and `μ_n` is the same supremum over
rectangles.

> **Theorem.** For every `n ≥ 2`:
>
> 1. `log₂ ((n+1)/2) ≤ μ_n ≤ τ_n ≤ U_n / log 2`, where `U_n = −∫₀¹ log(2 sin(π y / 2n)) dy < log n`; the bound
>    `U_n / log 2` holds for the entropy per tile of every nonempty finite region;
> 2. `log (e n / π) − 7/√n ≤ μ_n log 2`.
>
> Consequently `τ_n − log₂ n` and `μ_n − log₂ n` both tend to `log₂ (e / π) = −0.2088…` as `n → ∞`.

Here `log` is the natural logarithm. No hypothesis is assumed.

The explicit lower bound 2 says something only for larger `n`: its left side is negative for `n ≤ 10`.

## What is proved, and what is not

Proved in Lean: the theorem above, exactly as stated in [`Challenge.lean`](Challenge.lean).

**Not** formalized, although it appears in the article:

- the identification of `μ_n` with the limit of the entropy per tile over large rectangles (Chen and Kargin, Electron.
  J. Combin. 30 (2023), P2.15, [doi:10.37236/10991](https://doi.org/10.37236/10991), Theorem 2.2). Here `μ_n` is a
  supremum. The same holds for the description of `τ_n` as a limit;
- the upper bound with an explicit error, `τ_n log 2 ≤ log (e n / π) + π² / (60 n²)`;
- the strict inequality `U_n / log 2 < log₂ n − 0.158`; only `U_n < log n` is proved;
- the monotonicity of `U_n − log n`;
- the appendix of the article: the lower bound with an error `O(1/n)`;
- the other remarks and examples of the article (dominoes, table of numerical values).

## Differences with the article

The formal proof establishes the statements above by arguments which are not always those of the article.

- Upper bound: no singular values and no exterior powers. Operator norms of nonnegative matrices are bounded with
  explicit positive eigenvectors (determinants) and with copies of the region.
- Lower bound: no Shannon entropy. One application of Jensen's inequality per step, with an explicit guess of the new
  positions from the new word.
- The construction takes `⌈2√n⌉` letters of each colour instead of `⌈√n⌉`, and gives the constant `7` in the lower
  bound. The article states a sharper constant for large `n`; it is not proved here.
- In the lemma which passes from bands to rectangles, the connections between two words have a length which is not made
  explicit.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib, and states
`RibbonStatement.finiteBounds`, `RibbonStatement.explicitLowerBound` and `RibbonStatement.limits`. Its three `sorry` are
intentional: they are the statements to be proved. The proofs, with the same names, are in
[`Solution.lean`](Solution.lean) (through `Audit/Equivalence.lean`). [`comparator.json`](comparator.json) describes this
pair for Comparator. [`formalization.yaml`](formalization.yaml) records sources, authorship, use of AI and review status.

`Set.ncard` and `sSup` return `0` on sets which are infinite, empty or unbounded. `Audit/Sanity.lean` proves that this
does not occur here: the set of tilings is finite, and the two sets of values are nonempty and bounded. It also proves
that an `n`-ribbon has `n` cells and that `μ_n > 0`.

`Audit/SmallCases.lean` computes small cases with the same definitions; an independent count in Python gives the same
values.

| region | ribbons | tilings |
|---|---|---|
| 2×2, 2×3, 3×4, 4×4 | dominoes | 2, 3, 11, 36 |
| 2×2, 3×3, 6×4 | 3-ribbons | 0, 6, 235 |

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the axioms and the statement
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`. The expected axioms are the three
standard ones: `propext`, `Classical.choice`, `Quot.sound`. The script does not compare the definitions of
`Challenge.lean` with those of `Audit/Statement.lean`; this is the role of Comparator.

### Second check by the kernel

`#print axioms` does not reveal a declaration that was added without being examined by the kernel. `check.sh` searches the
sources for the option that allows this. A stronger check submits the compiled code to the kernel once more, with the
program `leanchecker` that comes with Lean. The 28 modules of this folder have been accepted by it, one at a time:

```bash
bash scripts/kernel_check.sh                              # all modules, one after the other
bash scripts/kernel_check.sh RibbonTilings.Estimates      # one module
```

Do not run `leanchecker RibbonTilings`: it checks all modules at the same time, which can exhaust the memory. Mathlib is
taken as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Audit/` | the same statements, their proofs from the library, sanity checks, small cases |
| `RibbonTilings/Defs.lean`, `Tests.lean` | definitions, small cases |
| `RibbonTilings/OpBound.lean`, `Path.lean`, `LevelOp.lean`, `Upper.lean`, `UpperBound.lean` | upper bound |
| `RibbonTilings/Histories.lean`, `Lower.lean`, `Limits.lean` | words and regions, lower bound for `τ_n`, limits |
| `RibbonTilings/Laws.lean`, `OneColour.lean`, `Signs.lean`, `Process.lean`, `Entropy.lean`, `Average.lean`, `Estimates.lean` | the random construction and its estimates |
| `RibbonTilings/Words.lean`, `Walks.lean`, `Rectangle.lean`, `Closing.lean`, `ClosingProof.lean` | from bands to rectangles |

## Origin of the code

The files were written for this project, on top of Mathlib. No code from another formalization is included.

## Use of AI tools

This work relies heavily on AI systems. The original manuscripts were prepared with Astra 6.3. Claude (Anthropic; the
models Opus 5.6 and Sonnet 5.6, used through Claude Code) was then used to prepare the present version and the formal
proof. The author, Emma Vine, directed the work. No human expert has reviewed it. The statements above have been checked
by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
