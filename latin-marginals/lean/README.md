# Prescribing the marginals of a random Latin square

This folder contains formal proofs, in Lean 4 with Mathlib, of three theorems on random Latin squares and random
one-factorizations with prescribed probabilities. The numbers `P(L(i,j) = k)`, for a random Latin square `L` of order `n`, form
an `n × n × n` array of nonnegative numbers with all line sums equal to one (a *tristochastic* array). An array is called
*realizable* if it comes from a random Latin square in this way. For a random one-factorization of the complete graph `K_N`,
`N` even, with `N-1` numbered colours, the numbers `w(e,γ) = P(e has the colour γ)` satisfy

> (S) the sum of `w(e,γ)` over the colours `γ` is one for each edge `e`, and its sum over the edges `e` at `v` is one for each
> vertex `v` and each colour `γ`.

> **Theorem 1.1.** For every `c > 0` there are `κ > 0` and `n₀`, depending only on `c`, such that for `n ≥ n₀` every
> tristochastic array of order `n` with entries between `c/n` and `κ/log n` is realizable.

> **Theorem 1.4.** For every `c > 0` there are `κ > 0` and `N₀` such that for every even `N ≥ N₀` and all numbers `w(e,γ)` between
> `c/N` and `κ/log N` with (S) there is a random one-factorization of `K_N` in which `e` has the colour `γ` with probability
> `w(e,γ)`, for all `e` and `γ`.

> **Theorem 1.8.**
> (a) Let `n` be even. Every tristochastic array of order `n` with `|w(i,j,k) - 1/n| ≤ 1/(8n)` is realizable.
> (b) Let `N` be divisible by 4. The conclusion of Theorem 1.4 holds for all `w` with (S) and
> `|w(e,γ) - 1/(N-1)| ≤ 1/(8(N-1))`.

The probabilities are exact, without error term, and no hypothesis is assumed.

- Article: Emma Vine, *Prescribing the marginals of a random Latin square*
  ([`../article/latin-marginals.pdf`](../article/latin-marginals.pdf)). DOI: [doi:10.5281/zenodo.25642089](https://doi.org/10.5281/zenodo.25642089).

A formal proof of a theorem does not certify the text of the article, which has to be read on its own. The work has not been
reviewed by an independent human expert.

## What is verified, and what is not

| Statement of the article | In Lean |
|---|---|
| Theorem 1.1 | verified (`Marginals.Full.latin_marginals_interior`; `mainTheorem` with abbreviations) |
| upper bounds `n^(-β)` and `C/n` (remark after Theorem 1.1) | verified (`powerTheorem`, `boundedTheorem`) |
| Theorem 1.4 | verified, by another proof (`Marginals.Factor.factorization_marginals_interior`; `factorMainTheorem` with abbreviations) |
| Theorem 1.8(a), 1.8(b) | verified (`Marginals.latin_marginals`, `Marginals.factorization_marginals`) |
| the larger bounds `n²/(8(n-1)³)` and `1/(8(N-3))` at the end of Section 5 | verified (`latin_marginals_radius`, `factorization_marginals_radius`) |
| Theorem 1.2 (entropy, all boxes) and Corollary 1.3 | **not verified** |
| the written proof of Theorem 1.4 (Section 7), and Theorem 1.5 (Hamilton decompositions) | **not verified** |
| Theorem 1.6 (smaller entries), Theorem 1.7 (counterexamples), Section 6.2 | **not verified** |
| Lemma 3.1, Lemma 3.6, Proposition 3.2 as they are written | **not verified**; see below |

No value of `κ`, `n₀` and `N₀` is stated. The values given by the proofs are extreme: in Theorem 1.1, `κ` contains the factor
`exp(-2K)`, where `K` is of order `c^(-5)` for small `c`.

## Differences with the written proof

**Theorem 1.4.** The article deduces it from theorems of Edmonds and of Kühn and Osthus. The formal proof is a different one, which
depends on Mathlib only. It is outlined in [`PROOF_ONE_FACTORIZATIONS.md`](PROOF_ONE_FACTORIZATIONS.md).

**Theorem 1.1.** The formal proof has the steps of Section 3, with the constants of Section 3.2 for `ε = a/100`, but it does not
use a random process.

| Article | In Lean |
|---|---|
| random process; conditional probabilities of the last symbols (Section 3.6, Lemma 3.6) | for a given linear form, the conditional expectation of the form is followed; at each step a permutation in the support of Birkhoff's distribution is chosen for which this value, minus a multiple of the potential, is at least its mean |
| random order of the symbols | an order at least as good as the mean, for the given form |
| Lemma 3.1, perturbation `w/25` | separation used twice, for arrays between `w/2` and `3w/2`, error one third |
| `κ = κ₁/2` | `κ = 2κ₁/3` |
| Section 5: norm `‖λ‖_*` | the form is bounded directly |

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its ten `sorry` are intentional: they are
the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml) records
sources, authorship, use of AI and review status.

Some points deserve attention.

- A random Latin square is a function `p ≥ 0` of sum `1` on the finite set of Latin squares of order `n`, and the probability
  of `L i j = k` is the sum of `p L` over the squares with `L i j = k`. There is no measure space.
- `IsLatin` asks for bijective rows and columns. That the cells of a given symbol also form a permutation is a consequence
  (`IsLatin.symbol`). `IsProper` asks that two edges with a common vertex have different colours; since there are `N - 1`
  colours, every colour is a perfect matching (`IsProper.perfect`).
- In Theorems 1.1 and 1.4, `κ` and `n₀` (or `N₀`) are chosen after `c` and before `n` and `w`. The division `κ / log n` is `0` in
  Lean for `n ≤ 1`; this does not matter, because the hypotheses then contradict each other for `n = 1`.
- In Theorem 1.8, `w ≥ 0` is not a hypothesis because it follows from the bound. The cases `n = 0` and `N = 0` are included
  and trivial.

Other checks, proved in Lean in `Marginals/Checks.lean`, `Marginals/Full/Checks.lean`, `Marginals/Factor/Checks.lean` and
`Marginals/Factor/NonVacuity.lean`:

- `latin_necessary`, `factorization_necessary`: the hypotheses on the sums are necessary;
- `hypotheses_consistent`, `hypotheses_consistent_large`: for every `κ > 0` and `n` large there are arrays which satisfy the
  hypotheses of Theorem 1.1 with `c = 1/2` and which are far from constant: entries `(1 ± 1/2)/n` for even `n`, and, for every
  `n`, an array with an entry at least `κ/(2 log n)`;
- the same for Theorem 1.4 (`Marginals.Factor.hypotheses_consistent`, `Marginals.Factor.hypotheses_consistent_large`);
- `card_four`: `K_4` has six one-factorizations with numbered colours;
- `latin_hypotheses`: nonconstant arrays which satisfy the hypotheses of Theorem 1.8(a);
- `latin_two_unique`: for `n = 2` the distribution is unique.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

Once Mathlib is downloaded, the build took about 15 minutes with one job at a time (`LEAN_NUM_THREADS=1`) on a desktop computer
which was also busy with other work. Every file was compiled with a memory limit of 3 GB.

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`. The expected axioms are the three standard
ones: `propext`, `Classical.choice`, `Quot.sound`. The script also checks that every definition and statement of
`Challenge.lean` is the same in the proved version (`scripts/CompareStatement.lean`). Comparator does this independently.

A stronger check submits the compiled code to the kernel once more, with the program `leanchecker` that comes with Lean, one
module at a time. Mathlib is taken as compiled.

This takes about 15 minutes and less than 3 GB of memory:

```bash
bash scripts/kernel_check.sh                              # all modules, one after the other
bash scripts/kernel_check.sh Marginals.Full.Main          # one module
```

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Marginals/Statement.lean` | definitions and statements |
| `Marginals/Averaging.lean`, `Duality.lean` | uniformly random names; separation of a point from a finite set |
| `Marginals/LatinCore.lean`, `LatinSquares.lean` | Theorem 1.8(a) |
| `Marginals/FactorPairing.lean`, `FactorCore.lean`, `OneFactorizations.lean` | Theorem 1.8(b) |
| `Marginals/Full/Defs.lean`, `Steps.lean` | vocabulary and steps of the proof of Theorem 1.1, as propositions |
| `Marginals/Full/Assembly.lean`, `Common.lean` | the steps imply the theorem; shared facts |
| `Marginals/Full/Separation.lean`, `Correction.lean`, `Draw.lean`, `Lines.lean`, `Codegree.lean`, `Constants.lean`, `Value.lean` | proofs of the steps |
| `Marginals/Full/Main.lean` | Theorem 1.1 |
| `Marginals/Factor/` | Theorem 1.4; the modules are described in `PROOF_ONE_FACTORIZATIONS.md` |
| `Marginals/Checks.lean`, `Marginals/Full/Checks.lean`, `Marginals/Factor/Checks.lean`, `NonVacuity.lean` | checks of the definitions and of the hypotheses |
| `PROOF_ONE_FACTORIZATIONS.md` | outline of the formal proof of Theorem 1.4 |

## Use of AI tools

This work relies heavily on an AI system, Claude (Anthropic; the model Opus 5.6, used through Claude Code). It contributed to
all parts of the work: the statements, the proofs, the article and this formalization. The author, Emma Vine, directed the
work.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
