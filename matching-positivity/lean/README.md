# Positivity of the differences of matching numbers in random regular bipartite graphs

This folder contains a formal proof, in Lean 4 with Mathlib, of the graph positivity conjecture of Butera, Federbush and
Pernici for labelled graphs of fixed degree `d ≥ 3`, and of the bipartite case, for fixed degree `d ≥ 3`, of their two
conjectures on virial positivity. It is the folder `matching-positivity` of
<https://github.com/emmavine/asymptotic-combinatorics>.

The article is Emma Vine, *Positivity of the differences of matching numbers in random regular graphs* ([doi:10.5281/zenodo.25579974](https://doi.org/10.5281/zenodo.25579974)), in the folder
`matching-positivity/article` of the repository.

Let `m_i(G)` be the number of matchings with `i` edges of a `d`-regular graph `G` with `v = 2n` vertices, and let `Δ` be the
forward difference, `Δf(i) = f(i+1) − f(i)`. Put

- `D(i) = log(m_i(G)/d^i) − log(m_i(K_v)/(v−1)^i)`,
- `U(i) = −log(i! m_i(G))`,
- `J(i) = log((n−i)!)`.

> **Theorem.** Fix `d ≥ 3` and let `n → ∞`.
>
> 1. (Graph positivity.) Among the connected `d`-regular bipartite graphs on `2n` labelled vertices, the proportion of those
>    with `Δ^k D(i) < 0` for some `k ≥ 0`, `i ≥ 0`, `i + k ≤ n` tends to zero.
> 2. (Virial positivity, bipartite case.) In the same class, the proportion of the graphs with `Δ^k U(i) < 0` or
>    `Δ^k (U−J)(i) < 0` for some `k ≥ 2`, `i ≥ 0`, `i + k ≤ n` tends to zero.
> 3. (Theorem 1 of the article.) Among the `d`-regular bipartite graphs with two given parts of size `n`, connected or not, the
>    proportion of those for which `Δ^k D(i)`, `Δ^k U(i)` and `Δ^k (U−J)(i)` are all positive, for all `k ≥ 2`, `i ≥ 0`,
>    `i + k ≤ n`, tends to one.

No hypothesis is assumed. The orders `k` and the positions `i` are all treated at once, up to `k = n`.

## What is proved, and what is not

Proved in Lean: the theorem above, exactly as stated in [`Challenge.lean`](Challenge.lean).

**Not** formalized, although it appears in the article:

- graphs that are not bipartite (Theorem 2): so the conjectures on virial positivity are proved here in the bipartite case only;
- graphs counted up to isomorphism (Proposition 1.1): the graphs are labelled here;
- degree two (Theorem 5), for connected graphs or not;
- the optimal exponent of `(n−i)!` (Theorem 3) and the limit law of the matching numbers (Theorem 4);
- the intermediate lemmas of the article as they are written there.

No rate of convergence is given, and the degree is fixed. The conjectures on virial positivity do not fix the degree in their
source; the version with all degrees together is not treated, here or in the article.

## Differences with the article

The plan is the same: the differences of the logarithms of the mean matching numbers give a gain; the matching numbers of the
configuration model have an orthogonal decomposition whose terms decay exponentially, uniformly up to order `n`; short cycles
explain the rest. The last part differs. The article proves a limit law (Theorem 4). The formal proof only shows that a norm
of the logarithm of the normalized matching numbers is bounded in probability, which suffices. It compares the matching numbers
in mean square with a truncated product over the short cycles, by exact averages and a transfer matrix, without convergence in
law and without Poisson variables.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib, and states
`MatchingPositivity.graphPositivity`, `bipartiteVirialPositivity` and `givenParts`. Its three `sorry` are intentional: they are
the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml) records
sources, authorship, use of AI and review status.

Some conventions of Lean deserve attention.

- The logarithm of `0` is `0` in Mathlib. This plays no role: the three properties include `m_i(G) > 0` for all `i ≤ n`.
- `fwdDiff 1` is the forward difference with step `1`, and `(fwdDiff 1)^[k]` its `k`th iterate.
- `d`-regular is written with the number of elements of the neighbour set of each vertex. A bipartite graph is a graph with a
  proper colouring with two colours (`SimpleGraph.IsBipartite`).
- A proportion is a quotient of two cardinalities, and `0 / 0 = 0`. `Audit/Sanity.lean` proves that the class of connected
  graphs is nonempty for large `n` (`eventually_nonempty`).
- The conjectures on virial positivity speak of biconnected graphs. A connected regular bipartite graph of degree at least two is
  biconnected (proof of Lemma 7.1 of the article); this remark is not formalized.

Other checks of the definitions, proved in `Audit/Sanity.lean`: the matching numbers `1, 6, 3` of `K_4` and `1, 4, 2` of a
cycle of length four; `D = 0` for the complete graph compared with itself; graph positivity fails for a graph without edges.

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
program `leanchecker` that comes with Lean. The 26 modules of this folder which contain declarations have been accepted by it, one
at a time (about 12 minutes in all):

```bash
bash scripts/kernel_check.sh                              # all modules, one after the other
bash scripts/kernel_check.sh MatchingPositivity.Virial    # one module
```

Do not run `leanchecker MatchingPositivity`: it checks all modules at the same time, which can exhaust the memory. Mathlib is
taken as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `MatchingPositivity/Statement.lean`, `Main.lean` | the same definitions and statements, used by the proof; the three theorems |
| `Audit/Sanity.lean` | checks of the definitions |
| `MatchingPositivity/Newton.lean`, `Control.lean` | a norm on functions on `{0, …, n}` that controls all differences |
| `MatchingPositivity/Harmonic.lean`, `Decomposition.lean`, `Normal.lean` | orthogonal decomposition of the matching numbers |
| `MatchingPositivity/Coefficient.lean`, `DecayBound.lean`, `Decay.lean`, `LimitCoeff.lean`, `SecondMoment.lean` | uniform exponential decay, limit of the second moment |
| `MatchingPositivity/Orbit.lean`, `Planted.lean`, `Trace.lean`, `Moments.lean`, `Classes.lean` | short cycles, with and without a planted matching |
| `MatchingPositivity/Approx.lean`, `LogBound.lean` | the logarithm is bounded in probability |
| `MatchingPositivity/Means.lean`, `Complete.lean` | the gain of the means, complete graphs |
| `MatchingPositivity/Simple.lean`, `Model.lean`, `Virial.lean`, `Connected.lean` | from configurations to simple graphs and connected graphs |

## Origin of the code

The files were written for this project, on top of Mathlib. No code from another formalization is included.

## Use of AI tools

This work relies heavily on AI systems. The original manuscript was prepared with Astra (versions 6.2 and 6.3). Claude
(Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code) was then used to prepare the present version of the
article and the formal proof. The author, Emma Vine, directed the work. No human expert has reviewed it. The statements above
have been checked by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
