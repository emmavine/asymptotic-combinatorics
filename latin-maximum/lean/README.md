# The maximum number of transversals in a Latin square

Lean 4 proofs for [Emma Vine's article](../article/latin-maximum.pdf), [doi:10.5281/zenodo.25791231](https://doi.org/10.5281/zenodo.25791231). Start with
[Challenge.lean](Challenge.lean), which imports only Mathlib. [Solution.lean](Solution.lean)
imports the proofs under the same names. The seven exercises in the first file are the only
places where proofs are left open. The solution uses no exercises as assumptions.

## The results

A transversal is an unordered set of cells meeting every row, column and symbol once.
Write $T(L)$ for its count in a Latin square $L$ of order $n$, and put

$$
\mathcal T_n = e^{-1/2}\frac{(n!)^2}{n^{n-1}} \qquad (n>0).
$$

A square $P$ is **admissible** if three independent bijections from its rows, columns and
symbols to an abelian group satisfy $c(P(i,j))=a(i)+b(j)$ and the sum of all group elements
is zero. Write $s$ for the number of cells where $L$ and $P$ differ, and $r=s/n$.

The names in the table are in the namespace `PerfectCovers`.

| Article | Statement | Lean proof |
|---|---|---|
| Theorem 1.1 | The maximum of $T(L)/\mathcal T_n$ is $1/2+o(1)$ for $n\equiv2\pmod4$ and $1+o(1)$ otherwise. | [`maximum_limit`](PerfectCovers/Main.lean) |
| Theorem 1.2 | For fixed $\delta>0$, every sufficiently large square with $T(L)\ge(1/2+\delta)\mathcal T_n$ admits an admissible $P$ with $s\le C_\delta n$. | [`half_stability`](PerfectCovers/Half/Conclusion.lean) |
| Theorem 1.3 | Along any sequence of orders tending to infinity, $T(L)/\mathcal T_n\to1$ if and only if eventually one can choose admissible $P$ with $r\to0$. | [`stability_iff`](PerfectCovers/Maximum/Sequences.lean) |
| Theorem 1.3 | At every sufficiently large odd order or multiple of four a maximizer exists and every maximizer is admissible. | [`admissible_maximizers`](PerfectCovers/Maximum/Branches.lean) |
| Proposition 3.2 | For any two Latin squares of the same sufficiently large order, $T(L)-T(P)=O(r\mathcal T_n)$. | [`edit_bound`](PerfectCovers/Groups/Stability.lean) |
| Proposition 3.2 | For admissible $P$, uniformly at large orders, $T(L)=T(P)(1-r+O(r^2))$. | [`edit_cost_direct`](PerfectCovers/Groups/Direct.lean) |
| Proposition 3.2 | For admissible $P$ and $0<s\le\eta n$, one has $T(L)<T(P)$ for some fixed $\eta>0$ and all sufficiently large $n$. | [`strict_loss_direct`](PerfectCovers/Groups/Direct.lean) |

`maximumCount` is the finite supremum over **all** labelled Latin squares. The natural
count is cast to the reals before division by `latinTop`, which equals $\mathcal T_n$ at
positive orders. The stability statement uses filters. Taking `atTop` on the natural
numbers gives the sequence statement, allowing repetitions and arbitrary initial orders.
The reference count in that statement is $\mathcal T_n$ even at orders congruent to two
modulo four.

The reduction leaves open which admissible groups maximize the count, as well as the
identity of the maximizers at orders congruent to two modulo four. The gap in Theorem 1.2
is fixed before the constant and the order threshold are chosen.

## Where the proofs are

The 167 modules in [PerfectCovers](PerfectCovers) include the
[additive stationary formula](PerfectCovers/Full/Formula.lean),
[deletion and prescribed-cell bounds](PerfectCovers/Holes/Estimate.lean),
[exact completion for admissible tables](PerfectCovers/Groups/Completion.lean)
and the [deterministic construction](PerfectCovers/Binary/Estimate.lean).

All 185 supporting modules in [NearTransversals](NearTransversals) are included.
In particular, [LatinEstimates.lean](NearTransversals/LatinEstimates.lean) proves
`NearTransversals.weighted_all_sizes` and `NearTransversals.near_estimate`.
For the deletion bound Lean completes the restricted array, removes one more triple and
applies the weighted estimate for partial matchings. For admissible tables it combines
exact completion with the estimate for size $n-1$. The article also uses the stationary
formula and a direct estimate for weighted full diagonals. The formalization makes
no separate claim for that general weighted assertion, specific numerical constants
in the proof or historical comparisons.

## Reproducing the checks

Use a standalone copy of this folder with [elan](https://github.com/leanprover/elan),
Git and Bash. The toolchain and manifest pin Lean 4.36.0 and Mathlib v4.36.0.
Run the following commands in this folder. On Windows, use Git Bash.

```bash
lake exe cache get
bash check.sh
```

Allow a few hours for a first build. The last line should be `== All checks passed`.
For just the source scan use `bash check.sh --sources-only`.

1. [check.sh](check.sh) scans the proof sources and builds both interfaces and the libraries.
2. [CompareStatement.lean](scripts/CompareStatement.lean) compares all 21 definitions,
   two auxiliary proofs and the seven exercise statements. Lean shares a certificate that
   the numeral 2 is at least two within each module. The single exercise file names the
   second certificate explicitly to match both proof modules. Lean warns about that
   generated name and the seven deliberate exercise placeholders.
3. [PrintAxioms.lean](scripts/PrintAxioms.lean) checks 27 theorems, including the seven
   above. It allows only `propext`, `Classical.choice` and `Quot.sound`. It also checks
   private declarations. The sole unsafe helper generated by Lean reads the constructor
   tag of `NearTransversals.Kind`. The script checks its name, defining module and body.

After a build, `bash scripts/kernel_check.sh` runs `leanchecker` once per proof module.
The option `--list` shows the selection without replay. The four choices `--part 1/4`
through `--part 4/4` cover the libraries and `Solution` exactly once.

Local checks compared the compiled statements, definitions and auxiliary proofs,
and checked the axioms and private declarations. These checks used audited compiled
modules for unchanged sources. The public workflow of this repository makes a
clean build and compares the statements and the axioms at each change. [comparator.json](comparator.json) lists
the seven targets. [formalization.yaml](formalization.yaml) records the scope and review.

## Use of artificial intelligence

The author directed the project and selected the questions and results.
Astra 6.3, used through Codex, and Neon developed the original mathematical arguments. Astra 6.3
also developed the final proofs, wrote the Lean formalization and the manuscript, and checked
references. Separate sessions of the same model were used for mathematical review and for the audit
of the formal statements. Claude Opus 5.6 (Anthropic) was used for a further literature search, a
last check of the formal statements and small edits of the text.
No human expert has reviewed the proofs.

## License

See the [Apache License 2.0](LICENSE) and [NOTICE](NOTICE) for the origin of the code.
