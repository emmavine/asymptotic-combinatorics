# Random tours in every positive pseudo-dimension

This folder contains a formal proof, in Lean 4 with Mathlib, of the limit of the random travelling salesman problem in
every positive pseudo-dimension. It is the folder `random-tours` of
<https://github.com/emmavine/asymptotic-combinatorics>.

The article is Emma Vine, *Random tours in every positive pseudo-dimension* ([doi:10.5281/zenodo.25580049](https://doi.org/10.5281/zenodo.25580049)), in the folder `random-tours/article` of the
repository.

The edges of the complete graph `K_n` get independent costs with a common law on `[0,∞)` whose distribution function `F`
satisfies `F(t)/t^s → 1` as `t → 0`, where `0 < s < ∞`. Let `T_n` be the least cost of a tour.

> **Theorem.**
>
> 1. (Theorem 1 of the article.) If the costs have a finite `p`th moment, `1 ≤ p < ∞`, then `n^(1/s-1) T_n → β_{2,s}` in
>    `L^p`, where `0 < β_{2,s}`. The same holds for the least cost of a 2-factor.
> 2. (Theorem 2 of the article, first part.) For every integer `r ≥ 1` and every `s > 0`, the equation
>    `P(X ≥ x) = h_r(E (x+X)_+^s)` has exactly one solution in law, and `P(|X| ≥ t) ≤ C exp(-c t^s)`.

Here `h_r(a)` is the probability that a Poisson variable of mean `a` is less than `r`, and
`β_{r,s} = s/(2(s+1)) · E (X_1+X_2)_+^(s+1)` for independent copies `X_1, X_2` of the solution. No hypothesis is assumed.

## What is proved, and what is not

Proved in Lean: the theorem above, exactly as stated in [`Challenge.lean`](Challenge.lean).

**Not** formalized, although it appears in the article:

- the endogeny of the recursive tree process (the last assertion of Theorem 2);
- Theorem 3: the essential uniqueness of almost optimal partial `r`-factors of regular graphs;
- Corollary 4: the essential uniqueness of almost optimal tours, and the limit law of their costs;
- hence Sections 7, 8 and 9 of the article;
- the probabilistic interpretation of the equation (formula (1.4)) and the existence of the recursive tree process: only
  the equation (1.2) is formalized;
- the whole of Remark 3.3;
- the formulas (4.3) and (4.4), and the identity at the end of Section 4 (the integral equal to `r`);
- the numerical values of the constant, including `β_{1,1} = π²/12` and `β_{2,1} = 2.0415…`;
- the intermediate lemmas and propositions of the article as they are written there.

## Differences with the article

The formal proof establishes the same statements by arguments which are not always those of the article.

- **The equation.** The variables are functions of one Gamma variable of parameter `r`. The lower bound for `P(X ≥ 0)` is
  explicit. In the proof of uniqueness the smallest shift between two laws is replaced by the largest distance between two
  quantile representations; the idea is the same.
- **Partial factors (Section 4).** On every finite graph, the messages of depth `k` started from `±λ/2` give a partial
  `r`-factor and a dual certificate of its optimality, up to the difference of the two families of messages. There is no
  study of the optimum on the limiting tree. The local limit is a binomial limit; no Poisson process is used.
- **A permutation with few cycles (Lemma 5.1).** Instead of the `k` smallest entries of the rows and columns of one
  array, there are `k` independent arrays, with the smallest entry of each row and column in each. The bound on the number
  of new arcs uses the level sets of integer potentials instead of alternating paths. The permutation which is kept is one
  with the fewest cycles among the optimal ones; the uniform choice among these only serves to bound an average, by counting
  invariant two-colourings.
- **Proof of Theorem 1 (Section 6).** The cutoff `λ` is fixed, large in terms of the error, instead of a sequence
  `λ_n → ∞`. Convergence in `L^p` for bounded costs follows from convergence in probability and a bounded moment of order
  `p+1`. For
  unbounded costs the caps are `t = 2` and `t/2 = 1`.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib, and states `Tours.tourLimit` and
`Tours.equationSolved`. Its two `sorry` are intentional: they are the statements to be proved. The proofs, with the same
names, are reached through [`Solution.lean`](Solution.lean). [`comparator.json`](comparator.json) describes this pair for
Comparator. [`formalization.yaml`](formalization.yaml) records sources, authorship, use of AI and review status.

Some conventions of Lean deserve attention.

- The vertices are `Fin n`. A cost is given to every element of `Sym2 (Fin n)`; those of the diagonal are never used.
- The least cost over an empty family is `0` in these statements. This happens only for `n < 3`
  (`Audit/Sanity.lean`, `tour_and_factor_exist`), which does not matter for the limit.
- A 2-factor is a set of edges without loops in which every vertex has degree 2.
- The `L^p` norm of Mathlib (`eLpNorm`) is `∞` for a function which is not measurable, so the statements contain
  measurability.
- The integrals of Mathlib are `0` for functions which are not integrable. A solution of the equation is required to have
  finite `A(x)`, and `0 < β_{2,s}` shows that the integral defining the constant is not such a default value.

Other checks of the definitions, proved in Lean in [`Audit/Sanity.lean`](Audit/Sanity.lean):

- `tourCost_one`: with all costs equal to one, the least cost of a tour is `n`;
- `hypotheses_satisfiable`: for every `s > 0` and every `p`, a law of costs and a solution of the equation exist which
  satisfy the hypotheses of Theorem 1.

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
`Challenge.lean` is the same in the proved version (`scripts/CompareStatement.lean`). Comparator does this independently.

### Second check by the kernel

`#print axioms` does not reveal a declaration that was added without being examined by the kernel. `check.sh` searches the
sources for the option that allows this. A stronger check submits the compiled code to the kernel once more, with the
program `leanchecker` that comes with Lean. The 37 modules of the proof and of the checks have been accepted by it, one at a
time:

```bash
bash scripts/kernel_check.sh                      # all modules, one after the other
bash scripts/kernel_check.sh Tours.Main           # one module
```

Do not run `leanchecker Tours`: it checks all modules at the same time, which can exhaust the memory. Mathlib is taken as
compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Tours/Statement.lean`, `Main.lean` | the same definitions, used by the proof; the proof of Theorem 1 |
| `Audit/Sanity.lean` | checks of the definitions |
| `Tours/Basic.lean`, `Cutoff.lean`, `Tails.lean`, `Equation.lean`, `Unique.lean` | the equation |
| `Tours/CapOrd.lean`, `Certificate.lean`, `Tree.lean`, `TreeMsg.lean`, `Sampling.lean`, `Quantile.lean`, `LawLimit.lean`, `EdgeLimit.lean`, `PartialLimit.lean`, `McDiarmid.lean`, `Concentration.lean` | partial factors in regular graphs |
| `Tours/ColorCount.lean`, `Relabel.lean`, `Potential.lean`, `Symmetry.lean`, `Expansion.lean` | a permutation with few cycles |
| `Tours/Rotation.lean`, `Merge.lean`, `Closing.lean`, `PathCover.lean`, `CycleList.lean`, `ShortCycles.lean` | from the cycles to one tour |
| `Tours/Split.lean`, `Construct.lean`, `GoodEvent.lean`, `Upper.lean`, `Bundle.lean` | construction of the tour |
| `Tours/LpTools.lean`, `Limit.lean` | bounded costs, convergence in `L^p` |

## Origin of the code

The files were written for this project, on top of Mathlib. The sampling of a tree inside a graph (`Tree.lean`,
`Sampling.lean`) and the integer potentials (`Potential.lean`) are adapted from the formalization in the folder
`random-assignment` of the repository. No code from a third party is included.

## Use of AI tools

This work relies heavily on AI systems. The original manuscript was prepared with Astra (versions 6.2 and 6.3). Claude
(Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code) was then used to prepare the present version of
the article and to write the formal proof. The author, Emma Vine, directed the work. No human expert has reviewed it. The
statements above have been checked by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
