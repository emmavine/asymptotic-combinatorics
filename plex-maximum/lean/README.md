# Maximizing the number of plexes in a Latin square

[Paper](../article/plex-maximum.pdf) · [Statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Verification script](check.sh)

Emma Vine

A duplex is a set of cells meeting every row, column and symbol twice.
For all sufficiently large orders, every square with the largest number
of duplexes is an abelian group table up to independent relabellings.

## What is proved

Fix a positive integer $r$. An $r$-plex meets each letter exactly $r$
times. It is counted once. With $N=rn$, put

$$
A_r(n)=\frac{(N!)^2}{n^N(r!)^{3n}},\quad
c_r=\exp\left(-\frac{1+(r-1)^3}{2r}\right),\quad D_r(n)=nc_r A_r(n).
$$

Call an abelian table admissible when $r$ times the sum of the elements
of the group is zero. Independent permutations of the three alphabets
are allowed. At all orders admitting such a table the maximum is
asymptotic to $D_r(n)$, and every maximizer is admissible at large
orders. The exception is odd $r$ and orders twice an odd number,
where the maximum is asymptotic to $D_r(n)/2$.

The following declarations are in the namespace `PlexExtrema`.

| Paper | Formal statements |
|---|---|
| Theorems 1.1 and 1.2 | `admissible_maximizers`, `maximum_all_orders`, `maximum_limit`, `even_admissible`, `odd_admissible`, `available`, `unavailable` |
| Theorem 1.3 | `half_stability`, `forward_stability`, `reverse_stability`, `stability_iff` |
| Equation (1.3) and Section 5 | `edit_bound`, `edit_cost`, `strict_loss` |
| Theorem 1.4 and admissible tables | `group_estimate`, `group_obstruction`, `group_existence`, `sharp` |
| Proposition 2.1 | `power_formula` |
| Section 6 | `binary_approximation` |
| Theorem 7.1 and its weighted estimate | `rare_duplexes`, `weighted_bound` |

For each fixed positive gap above half the scale, the distance to an
admissible table is at most linear in the order. The ratio tends to one
exactly when the distance is sublinear. For multiplication tables the
estimate is relative even for bounded abelianization. In the general
formula the error is additive, allowing cancellation of the powers.

These statements leave open the comparison of different abelian groups
of the same order, the exact maximizers in the exceptional case and
the existence of a duplex in every square of order at least two. The
thresholds depend on the index.

## Reading the proofs

Start at [PlexMaximum.Main](PlexMaximum/Main.lean). The directories
`Copies` and `Recovery` pass from weighted perfect matchings on copies
to plexes without repeated cells. `Groups` treats the group estimate
separately. `Half` and `Rigidity` handle convolution and the missing
labels. `Edits`, `Stability`, `Binary` and `Maximum` prove the extremal
results. `Rare` treats Luria's square by a finite weighted count.

The formulation uses sets of $rn$ cells with degrees at most $r$.
Summing degrees in each part forces equality. The functions in
`power_formula` have Euclidean norm one. The formal proof works at a
small cutoff and uses the real part directly. See the formal verification
section of the paper for the differences in the intermediate estimates.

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

The verification has four steps.

1. [Scan the sources](scripts/check_sources.py) and follow imports from
   `Solution`. All 722 proof modules must be reachable. Only the separate
   statements in `Challenge` contain the 22 deliberate `sorry` placeholders.
2. Build the six libraries and the two entry points separately.
   `Challenge` imports only Mathlib. The proofs do not import `Challenge`.
3. [Compare the compiled declarations](scripts/CompareStatement.lean).
   The 22 theorem types, 61 definitions and four generated auxiliary
   proofs must agree.
4. [Check declarations and axioms](scripts/PrintAxioms.lean), including
   private declarations. The sole unsafe helper permitted by this
   check is Lean's generated constructor tag for `NearTransversals.Kind`.
   The script checks its precise form. All 22 theorems use exactly
   `propext`, `Classical.choice` and `Quot.sound`.

After building, `bash scripts/kernel_check.sh` requests a separate
kernel replay of the libraries and `Solution`, one module at a time.
Use `bash scripts/kernel_check.sh --part 1/8` for the first of eight
parts and similarly for the others. [comparator.json](comparator.json)
lists the 22 statements. [formalization.yaml](formalization.yaml) records
the scope and provenance.

## Authorship and review

The author directed the project. Astra 6.3, used through Codex,
developed the original arguments. It
was also used to complete the proofs, develop the finite weighted estimate,
write the paper and the Lean formalization, and check references.
Independent AI sessions reviewed the mathematics and the paper and
audited the formal statements. Claude Opus 5.6 was used for a last literature
search, a last check of the formal statements and small edits. No human expert has reviewed the proofs.

## License

The Lean sources and verification tools are licensed under
[Apache 2.0](LICENSE). See [NOTICE](NOTICE) for provenance.
