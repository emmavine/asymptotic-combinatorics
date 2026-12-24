# The minimum cost of a random multi-index assignment

This folder contains a formal proof, in Lean 4 with Mathlib, of a two-sided estimate with an additive error for the random
axial multi-index assignment problem with `k >= 3` indices. It is the folder `multi-index-assignment` of
<https://github.com/emmavine/asymptotic-combinatorics>.

The article is Emma Vine, *The minimum cost of a random multi-index assignment*, in the folder
`multi-index-assignment/article` of the repository, [doi:10.5281/zenodo.25601752](https://doi.org/10.5281/zenodo.25601752).

The `n^k` cells of a `k`-dimensional array get independent exponential costs of mean one. An assignment is a set of `n`
cells which uses every value of every index exactly once. Let `C` be the least cost of an assignment.

> **Theorem** (the first assertion of Theorem 1 of the article). For every fixed integer `k >= 3`, with probability tending
> to one as `n -> infinity`,
>
> `e^(k-2) + 1/4 <= n^(k-2) C <= e^(k-2) + 18`.

The constants `1/4` and `18` do not depend on `k`. The rank from which the probability is close to one does depend on `k`:
nothing is claimed when `k` grows with `n`. No hypothesis is assumed.

## What is proved, and what is not

Proved in Lean: the theorem above, as stated in [`Challenge.lean`](Challenge.lean) (`MultiIndex.mainStatement18`, and
`MultiIndex.mainStatement` with an unspecified absolute constant).

**Not** formalized, although it appears in the article:

- the rest of Theorem 1: the lower bound by `l_k`, the inequality `l_k > e^(k-2) + 1/4` (Lean proves the bound
  `e^(k-2) + 1/4` directly, without `l_k`), and the constant `10.3` for `k >= 8`;
- the bound `9.7` as `k -> infinity`;
- Corollary 1.1, that is, everything about the expectation `E C`;
- Theorem 2: costs with `P(cost <= t) ~ t^s` near zero, for any `s > 0`, including `s = 1`: the formal statement is about
  exponential costs only;
- the general proposition on schedules and its corollary for infinite schedules, for any `s > 0`;
- the numerical values and their table, including the predictions of the cavity method, which are not theorems.

## Differences with the article

The formal proof establishes the same statement by arguments which are not always those of the article.

- **Lower bound.** The typical event bounds the sum of `g(n^(k-1) cost)` with `g(x) = b exp(-b x)`, `b = e^(-(k-2))`,
  instead of `g(x) = log(1 + (e^b - 1) exp(-b x))`. It is controlled by an exponential moment instead of Chebyshev's
  inequality, and only the Laplace transform `1/(1+t)` of the costs is used. This gives `1/4` but not `l_k`.
- **Iteration.** The induction is on what remains to be paid: `Good` (in `MultiIndex/Defs.lean`) says that every large family
  of partial assignments of bounded size contains a cheap one. One step adds the square roots of the costs, using two
  independent fields. The article builds all the fields along a whole schedule and chooses the weights at the end.
- **Fragmentation.** The partial assignments are first enlarged to exactly `r` cells, so that the monotonicity of the
  factorial ratio in the sizes is not needed.
- **Last stages.** The size is halved until it is at most `n^(1/4)`, and one last stage finishes.
- **The constant 18.** The schedules are those of the article: for `k = 3, 4` the sizes `n`, `n/4`, `n/12`, then ratio
  `1/3`; for `k >= 5`, first size `2 e^(-(k-2)) n`, then ratio `1/4`. For `k >= 5` the constants are estimated slightly
  differently. A few inequalities between logarithms and square roots are checked inside the proof; `native_decide` does
  not occur.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its two `sorry` are intentional: they are
the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator.
[`formalization.yaml`](formalization.yaml) records sources, authorship, use of AI and review status.

Some conventions of Lean deserve attention.

- Indices are numbered from 0. A cell is a pair: the first index, and the function giving the `k-1` other ones.
- An assignment is given by `k-1` permutations of `Fin n`.
- `minCost` is an infimum over this finite set, which is never empty, so it is a minimum.
- `expMeasure 1` is the exponential law of rate one; `costLaw` is the product measure, hence the costs are independent.
  Costs are real numbers; they are positive almost surely.
- `k - 2` in the exponent `n^(k-2)` is a subtraction of natural numbers, and in `e^(k-2)` a subtraction of real numbers.
  Both are the usual ones since `k >= 3`.

Checks of the definitions, proved in Lean in [`Audit/Sanity.lean`](Audit/Sanity.lean):

- `isPerfect_iff`: the sets of cells which use every value of every index exactly once are exactly the sets of cells of
  the families of `k-1` permutations;
- `minCost_one`, `minCost_two_two`, `minCost_three_two`: the least cost written out for `n = 1`, and for `n = 2` with
  `k = 2, 3`;
- `cost_tail`: each cost exceeds `t >= 0` with probability `exp(-t)`.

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

`#print axioms` does not reveal a declaration that was added without being examined by the kernel. `check.sh` searches the
sources for the option that allows this. A stronger check submits the compiled code to the kernel once more, with the
program `leanchecker` that comes with Lean. The 17 modules of the proof and of the checks have been accepted by it, one at a
time:

```bash
bash scripts/kernel_check.sh                      # all modules, one after the other
bash scripts/kernel_check.sh MultiIndex.Main      # one module
```

Do not run `leanchecker MultiIndex`: it checks all modules at the same time, which can exhaust the memory. Mathlib is taken
as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `MultiIndex/Statement.lean`, `Main.lean` | the same definitions, used by the proof; the two theorems |
| `Audit/Sanity.lean` | checks of the definitions |
| `MultiIndex/LowerBound.lean`, `LowerMain.lean` | the lower bound |
| `MultiIndex/Defs.lean`, `Skeleton.lean` | the steps of the upper bound, and the theorem deduced from them |
| `MultiIndex/ExpLaw.lean`, `Split.lean`, `Simplex.lean`, `Count.lean` | exponential variables, splitting of the costs, counting |
| `MultiIndex/Fragment.lean`, `Step.lean`, `Tail.lean` | fragmentation, one stage, the last stages |
| `MultiIndex/Series.lean`, `Exponent.lean`, `Numeric.lean` | the exponent of the second moment and the constant 18 |

## Origin of the code

The files were written for this project, on top of Mathlib. No code from a third party is included.

## Use of AI tools

This work relies heavily on AI systems. The research, the article and the formal proof were produced by Claude Opus 5.6 and
Claude Sonnet 5.6 (Anthropic), used through Claude Code. The author, Emma Vine, directed the work. No human expert has
reviewed it. The statements above have been checked by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
