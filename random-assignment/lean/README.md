# Random assignment on regular bipartite graphs

This folder contains a formal proof, in Lean 4 with Mathlib, that the random assignment problem on a `d`-regular
bipartite graph has the limit `π²/6` as `d → ∞`, after normalisation by `n/d`. It is the folder `random-assignment` of
<https://github.com/emmavine/asymptotic-combinatorics>.

The article is Emma Vine, *Random assignment on regular bipartite graphs*,
[doi:10.5281/zenodo.25561433](https://doi.org/10.5281/zenodo.25561433).

Let `E` be a simple `d`-regular bipartite graph with `n` vertices on each side, give its edges independent exponential
costs of mean one, and let `C(E)` be the least cost of a perfect matching.

> **Theorem.** For every `1 ≤ p < ∞` and `ε > 0` there are `d₀` and `c > 0`, depending only on `p` and `ε`, such that
> for all `n ≥ d ≥ d₀` and every `d`-regular bipartite graph `E` on `n + n` vertices,
>
> `‖d C(E)/n − π²/6‖_p ≤ ε`  and  `P(|d C(E)/n − π²/6| > ε) ≤ exp(−c n)`.

No hypothesis is assumed. No expansion or connectivity is required.

The statement for the expected value, along any sequence of such graphs with `d → ∞`, is Conjecture 1 of
A. Frieze and T. Johansson, *Minimum cost matching in a random graph with random costs*
([arXiv:1504.00312](https://arxiv.org/abs/1504.00312), version 5).

## What is proved, and what is not

The statements are in [`Challenge.lean`](Challenge.lean), which imports only Mathlib.

| Lean name | Statement |
|---|---|
| `AssignmentStatement.uniformLimit` | the theorem above |
| `AssignmentStatement.conjectureOne` | `E[d C(E)/n] → π²/6` along every sequence of `d`-regular graphs with `d → ∞` |
| `AssignmentStatement.completeGraphFormula` | `E C(K_{n,n}) = 1 + 1/4 + … + 1/n²` |
| `AssignmentStatement.ringExample` | a ring of blocks is `d`-regular, and its normalised expected cost tends to `π²/6` |

The formal proof is that of Sections 3 to 5 and Appendix A of the article, for `d`-regular graphs with exponential
costs.

**Not** formalized, although it appears in the article:

- Theorem 1 for costs which are uniform on `[0, 1]`;
- Theorems 2 and 3 (other cost distributions, weighted graphs): Sections 7 and 8, among them the passage to a Poisson
  branching tree of Section 7.1, and the statements of Sections 3 to 5 for general weights or for `s ≠ 1`;
- the description of the perfect matchings of the ring of blocks and the explicit bounds of Proposition 6.1;
- Corollary 6.2, on adding edges.

## Differences with the article

The local rule of Section 4 and the comparison with `K_{d,d}` are the same in the article and in the formal proof. The
formal proof is not a line-by-line transcription: some steps are done differently.

- Lemma 3.2: a strictly concave objective takes the place of the lexicographic rule for ties.
- Lemmas 3.6 and 4.6: the number of centres is a small constant times `n`, instead of `o(n)`.
- Lemma 4.6: the patterns are counted with the Sauer–Shelah lemma instead of the faces of hyperplane arrangements.
- Duality: the prices are shortest path lengths.
- Uniformity over graphs: the constants are chosen before the graph, without an argument by contradiction.

## The complete graph

The value of the constant comes from `K_{n,n}`. The limit `π²/6` was proved by D. Aldous, and the formula for the
expectation is a conjecture of G. Parisi, proved by S. Linusson and J. Wästlund and by C. Nair, B. Prabhakar and
M. Sharma. Appendix A of the article and the formal proof follow the method of J. Wästlund, *An easy proof of the ζ(2) limit in the
random assignment problem*, Electron. Commun. Probab. 14 (2009), 261–269,
[doi:10.1214/ECP.v14-1475](https://doi.org/10.1214/ECP.v14-1475).

## The ring of blocks

Section 1.3 of A. Frieze, *The effect of adding randomly weighted edges*
([arXiv:2004.12986](https://arxiv.org/abs/2004.12986), version 6), states that the conjecture above is false, proposes
in general the bound `(n/d)(π²/6 + 1/2)`, and describes a family of graphs to show that the term `1/2` cannot be
removed: copies of `K_{d,d}` minus an edge, joined in a cycle by single edges. `AssignmentStatement.ring` is this
construction, the edge removed in each block being joined to the next block. These graphs are `d`-regular, and
`ringExample` states that `d C/n` has mean close to `π²/6` for large `d`, uniformly in the number of blocks. We have not
consulted the journal versions of the two papers.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). Its four `sorry` are intentional: they are the statements to be
proved. The proofs, with the same names, are in [`Solution.lean`](Solution.lean) (through `Audit/Equivalence.lean`).
[`comparator.json`](comparator.json) describes this pair for Comparator.
[`formalization.yaml`](formalization.yaml) records sources, authorship, use of AI and review status.

Some notions take a value by convention in degenerate cases: `minCost` is `0` if there is no perfect matching, an
integral is `0` if the function is not integrable. `Audit/Sanity.lean` proves that this does not occur here: a regular
graph of positive degree has a perfect matching, and the normalised error is measurable and belongs to every `L^p`. It
also proves that `d`-regular graphs exist for all `d ≤ n`, that one cost has mean `1`, and that `E C(K_{n,n})` equals
`1`, `5/4`, `49/36` for `n = 1, 2, 3`.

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
program `leanchecker` that comes with Lean. The modules of this folder have been accepted by it, one at a time:

```bash
bash scripts/kernel_check.sh                              # all modules, one after the other
bash scripts/kernel_check.sh RandomAssignment.Assembly    # one module
```

Do not run `leanchecker RandomAssignment`: it checks all modules at the same time, which can exhaust the memory. Mathlib
is taken as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Audit/` | the same statements, their proofs from the library, sanity checks, the ring of blocks |
| `RandomAssignment/Statement.lean`, `Theorem.lean` | definitions and the theorem |
| `RandomAssignment/CompleteGraph/` | the complete graph |
| `RandomAssignment/LocalRule/` | the local rule, the exploration of a finite tree, the assembly of the theorem |
| `RandomAssignment/Half.lean`, `Net.lean`, `Centres.lean`, `Prices.lean`, `Duality.lean` | the optimal prices |
| `RandomAssignment/CentreTest.lean`, `Comparison.lean` | the law of large numbers for all prices; the comparison |
| `RandomAssignment/McDiarmid.lean`, `Assembly.lean`, `Basic.lean`, `Defs.lean`, `Hypotheses.lean` | concentration, `L^p` convergence, common definitions |

## Origin of the code

The files were written for this project, on top of Mathlib. No code from another formalization is included.

## Use of AI tools

This work relies heavily on AI systems. The original manuscripts were prepared with Astra 6.3. Claude (Anthropic; the
models Opus 5.6 and Sonnet 5.6, used through Claude Code) was then used to prepare the present version and the formal
proof. The author, Emma Vine, directed the work. No human expert has reviewed it. The statements above have been checked
by the Lean kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
