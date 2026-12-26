# The trilinear norm of a random Latin square

This folder contains formal proofs, in Lean 4 with Mathlib, of the main results of the article below, without any
hypothesis.

A Latin square `L` of order `n` is seen as the set of its triples (row, column, symbol). For vectors `x`, `y`, `z` let

    Λ(x,y,z) = sum of x_r y_c z_s over the triples of L  -  (sum x)(sum y)(sum z) / n

and for sets `X`, `Y`, `Z` let `L(X,Y,Z)` be the number of triples of `L` in `X × Y × Z`. As `n` tends to infinity, for a
uniformly random Latin square, with probability `1 - o(1)`:

| Statement (`C`, `A` are constants) | In Lean, for Latin squares | For one-factorizations of `K_N` |
|---|---|---|
| `abs(Λ(x,y,z)) <= C ‖x‖ ‖y‖ ‖z‖` for all `x`, `y`, `z` | `Spectre.theoremTrilinear` | `SpectreKN.trilinear` |
| every union of `k` rows (rounds) has norm at most `C √k` on the vectors of sum zero | `Spectre.theoremSections` | `SpectreKN.sections` |
| `abs(L(X,Y,Z) - xyz/n) <= A √(xyz)` for all `X`, `Y`, `Z` | `Discrepancy.theorem_discrepancy` | `DiscrepancyKN.theorem_discrepancy` |
| every empty box has volume at most `A² n²` | `Discrepancy.theorem_emptyBoxes` | `DiscrepancyKN.theorem_emptyBoxes` |
| for every large `n` there is such an object with the property of the third line | `Discrepancy.theorem_existence` | `DiscrepancyKN.theorem_existence` |

Here `x`, `y`, `z` in the last three lines are the sizes of `X`, `Y`, `Z`. The discrepancy is deduced from the trilinear
bound, applied to indicator vectors.

- Article: Emma Vine, *The trilinear norm of a random Latin square* ([`../article/trilinear-norm.pdf`](../article/trilinear-norm.pdf)).
  DOI: [doi:10.5281/zenodo.25650768](https://doi.org/10.5281/zenodo.25650768).

A formal proof of a theorem does not certify the text of the article, which has to be read on its own. The work has not
been reviewed by an independent human expert.

## What is not verified

- The theorem of the article on three rows of a random Latin square.
- The corollary of the article on the spectral gap of all unions of at least four rounds of a random one-factorization.
- The lower bound for unions of rows; the upper bound for weighted sums of rows with general weights, and with
  `min(k, n-k)` in place of `k`.
- The existence of a Latin square with the trilinear bound (it follows at once from the theorem).
- The values of the constants, such as `2600`: the formal theorems only say that some constant exists.
- The appendix on the direct proof of the discrepancy with an explicit constant.
- The numerical data and the remarks of the article.
- What the article says about the literature.

## Origin of the question and of the proof

The question on the discrepancy is due to N. Linial and Z. Luria, *Discrepancy of high-dimensional permutations*
([arXiv:1512.04123](https://arxiv.org/abs/1512.04123)): Latin squares are the case of dimension two of their Conjectures
1.1 and 1.4. The trilinear form was studied by Eberhard, Manners and Mrazovic, who show that, for almost every Latin square, it is `o(√n)` times the
product of the norms.

The proof of the trilinear bound follows the method of Kahn and Szemeredi for the second eigenvalue of random regular
graphs: a net, and a different treatment of light and heavy terms. The joint treatment of the heavy terms of all scales,
which avoids a loss of logarithms, is an idea of Zhou and Zhu, used here in a form adapted to Latin squares. See the
article for the references.

Kopfova, Kwan, Montgomery and Petrova report, in an update on the page of their work on random Latin squares, that an AI
model seems to be able to answer the questions of their list, this one included. We have not seen these answers. **No
priority is claimed.**

The proof compares the first rows of a random Latin square with the *row by row construction*, in which each row is chosen
uniformly among the permutations compatible with the previous ones. The comparison in total variation is **not new**:
Mira, preprint [hexagon:2612.02237v1](https://hexagonmath.org/pdf/2612.02237v1), 14 December 2026, announces it in
Corollary 5.3, for more rows. According to its page, that preprint is mainly AI-generated and has not been verified by a
human. We have not verified its proofs, and no statement of it is used as a hypothesis here. The proof of the comparison
given here (`LatinSeq/`) takes the following from it, sometimes with a different proof:

| In this folder | Counterpart |
|---|---|
| `LatinSeq/Comparison/`: comparison of `log Z` for some rows of a Latin square and for a random regular graph, through cyclic words in which every row is repeated | Mira, Section 2.2 and Lemma 2.1; the same statement and essentially the same proof |
| `LatinSeq/ZeroFree/`, with `OneFactorizations/ClusterExpansion/` and `SaddlePoint/`: Gaussian representation, passage to perfect matchings by a Gamma variable | Mira, Appendix A; the Gaussian and Gamma identities are those of Divoux and Wang, *The maximum number of Hamiltonian cycles in tournaments*, [arXiv:2610.23755](https://arxiv.org/abs/2610.23755), Lemmas 3.4 and 3.5 and proof of Proposition 3.8 |
| `LatinSeq/Templates/`: reduction of `log Z` to finitely many subgraph counts; forests give constants | Mira, Appendix A and Section 2.2 |
| `LatinSeq/Dense/Conc.lean`: the mean deviation of `Z` has a small sum over the degrees | Mira, Proposition B.1; different proof |
| `LatinSeq/Lower/`: comparison of consecutive degrees along the construction | Mira, Appendix B and Section 5.2; the same losses at each degree, written without a coupling |
| `LatinSeq/TwoBlocks/`: random relabelling to separate two blocks of rows | idea of Mira, Lemma 5.1; different proof |
| `LatinSeq/Entropy/Gain.lean`: paying for the last rows by early blocks | idea of Mira, Sections 3 and 4; the use of two blocks in an entropy inequality is different |
| (not part of the statements here) `LatinSeq.numLatin_div_Pz`: the number of Latin squares is asymptotic to the product of the mean numbers of perfect matchings | Mira, Section 5, who also evaluates the product; not evaluated here |

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its ten `sorry` are intentional: they are
the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

Some definitions are tested on small squares in `Discrepancy/Tests.lean`, `DiscrepancyKN/Tests.lean` and
`Spectre/Tests.lean`.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

With Mathlib already compiled, the build took about 42 minutes, one file at a time, on a computer with 32 GB of memory where other programs were running.

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`.

A stronger check submits the compiled code to the kernel once more, with the program `leanchecker` that comes with Lean,
one module at a time:

```bash
bash scripts/kernel_check.sh                              # all modules, one after the other
bash scripts/kernel_check.sh Discrepancy.Main             # one module
```

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `Spectre/`, `SpectreKN/` | the trilinear bound for Latin squares and for one-factorizations: `Statement.lean`, the proofs |
| `Discrepancy/`, `DiscrepancyKN/` | the discrepancy: `Statement.lean`, lemmas used by the proofs, `Theorem.lean` |
| `LatinSeq/`, `Intercalates/`, `Schedules/` | files of intercalates/lean: comparison with the row by row construction, random matchings of an almost complete bipartite graph, martingales |
| `Sequential/`, `OneFactorizations/` | comparison of a random one-factorization with the sequential construction |

See [`NOTICE`](NOTICE). The numbers of lemmas in the comments are those of drafts and need not coincide with the article.

## Use of AI tools

This work relies heavily on an AI system. The statements, their proofs and the Lean code were produced with Claude
(Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code), except for the question, and for the ideas and
arguments credited to others above and in the article. The author directed the work.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
