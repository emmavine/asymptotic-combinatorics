# One-factorizations of dense pseudorandom regular graphs

This folder contains formal proofs, in Lean 4 with Mathlib, of asymptotic results on the number `Col(G)` of *ordered
one-factorizations* of a `g`-regular graph `G` on `N = 2n` labelled vertices: the partitions of its edges into `g`
numbered perfect matchings. Let `Z(G)` be the number of perfect matchings of `G`, let `z_j` be the mean of `Z` over all
`j`-regular graphs on `N` vertices, and let `P_g = z_1 ⋯ z_g`.

A *host* is a `g`-regular graph with `g ≥ c₀ N` and `‖A/g − J/N‖ ≤ N^(−δ)`, where `c₀ > 0` and `0 < δ < 1/10` are fixed,
`A` is the adjacency matrix, `J` the all-ones matrix and `‖·‖` the operator norm.

> **Theorem A (dense pseudorandom hosts).** As `N → ∞`, uniformly over the hosts:
>
> (i) `Col(G) = (1 + o(1)) · P_g · (Z(G)/z_g)^(g−1)`;
>
> (ii) `Z(G) = (N−1)!! (g/N)^n exp(1/2 + q/4 + Σ_{l≥3} (−1)^l tr(R^l)/(2l) − (q² + 2q)/(6N) + o(1/N))`,
>
> (iii) `Col(G) = (1 + o(1)) · (√2 e^(1/4))^(g−1) · (g!²/g^g)^n · exp(−g/(6N) + (g−1) γ)`,
>
> where `q = N/g − 1`, `R = A/g − J/N`, `M = (J − I)/(N−1) − A/g` and `γ = Σ_{l≥3} tr(M^l)/(2l) − q²/(4N)`.

> **Corollary B (unions of colours).** There is `κ₀ > 0` such that for `0 < κ ≤ κ₀`, in a uniform ordered
> one-factorization of a host, the union of the colours of a set `J` with `⌈N^κ⌉ ≤ |J| ≤ g − ⌈N^κ⌉` has relative entropy
> `o(1)` with respect to the uniform `|J|`-regular spanning subgraph of `G`, uniformly in `G` and `J`.

> **Theorem C (typical regular graphs).** Let `b = ⌊N^(1/200)⌋`. Uniformly for `b ≤ g ≤ N − 1 − b`, all but a proportion
> `o(1)` of the `g`-regular graphs `G` on `N` vertices satisfy `Col(G) = (1 + o(1)) · P_g`.

The formal theorems are `DenseHost.mainStatement`, `DenseHost.corollaryB` and `DenseHost.typicalGraphs`. They have no
hypothesis beyond those above, and `#print axioms` shows the three standard axioms of Lean only: `propext`,
`Classical.choice`, `Quot.sound`.

- Article: Emma Vine, *One-factorizations of dense pseudorandom regular graphs: an asymptotic formula*
  ([`../article/dense-host-factorizations.pdf`](../article/dense-host-factorizations.pdf)). DOI: [10.5281/zenodo.25616601](https://doi.org/10.5281/zenodo.25616601).
- Article on the complete graph, on which the proofs rest:
  [doi:10.5281/zenodo.25580271](https://doi.org/10.5281/zenodo.25580271).

For degrees `g ≤ N^(1/10)`, Theorem C follows from a theorem of Portier (arXiv:2610.28395, Theorem 1.2); see the article.

## What is verified, and what is not

| Statement of the article | In Lean |
|---|---|
| Theorem A (i), (ii), (iii) | verified (`DenseHost.mainStatement`) |
| Corollary B | verified (`DenseHost.corollaryB`) |
| Theorem C | verified (`DenseHost.typicalGraphs`) |
| numerical computations and the figures they give | **not verified** |

The formal proof does not follow the text of the article everywhere:

| Article | In Lean |
|---|---|
| lemma on the zero-free disc | norm hypothesis `‖A_H/j − J/N‖ ≤ 3 j^(−ρ)`, order `L` only shown to exist |
| counts of Section 5 | another proof, without the main cluster expansion theorem |
| lemma on `j`-factors | weaker bound `exp(−C N^(8/5))`, from Hall's theorem; another exponent separates the regimes of Section 8 |
| three lemmas on alternating paths (Section 7) | one count of closed alternating walks with distinct edges |
| proposition on the complete graph (Section 9) | part (ii) only, with error `C (j^(−1−ω) + N^(−2))`, by another proof |
| lower bound of Section 11 | the coupling is replaced by an estimate of the excess mass |
| Theorem A (ii) | no integral in `x`: a finite series in hafnians and Cauchy's formula |
| expansion of `z_j` in the dense range | polynomial interpolation from the range `j ≥ (N−1)/2`, known for the complete graph |

This table comes from a comparison of the statements and of some proofs, not from a line by line reading. A formal proof
of a theorem does not certify the text of the article: the text has to be read on its own. The work has not been reviewed
by an independent human expert. No rate of convergence and no explicit threshold is stated.

Tests of the definitions, checked by the kernel: `K_4`, `K_6`, the octahedron, the prism, `K_{3,3}` and the hexagon have
6, 720, 48, 6, 12 and 2 ordered one-factorizations (`DenseHost/SmallCases.lean`). The class of hosts is not reduced to
complete graphs (`DenseHost/Hosts.lean`, `DenseHost/Examples.lean`); it contains no bipartite graph.

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its three `sorry` are intentional: they are
the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0).

Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

On Windows, run `check.sh` in Git Bash. It has to end with `== All checks passed`.

### Second check by the kernel

A stronger check submits the compiled code to the kernel once more, with the program `leanchecker` that comes with Lean.
The modules are checked one at a time by

```bash
bash scripts/kernel_check.sh                        # all modules, one after the other
bash scripts/kernel_check.sh DenseHost.Main         # one module
```

Mathlib is taken as compiled.

## Contents

| Path | Contents |
|---|---|
| `Challenge.lean`, `Solution.lean` | the statements with Mathlib only; their proofs |
| `DenseHost/Statement.lean`, `Encoding.lean`, `Main.lean` | definitions and statements; the theorems |
| `DenseHost/Templates/PartIIFinal.lean`, `Step13Final.lean`, `MainOfPartII.lean` | parts (ii), (iii) and (i) of Theorem A |
| `DenseHost/CorollaryB.lean` | Corollary B |
| `DenseHost/Typical.lean` | Theorem C |
| `DenseHost/Defs.lean`, `Steps.lean`, `Known.lean` | objects of the proof, intermediate statements, facts on `K_N` |
| `DenseHost/Hosts.lean`, `OpNorm.lean`, `Examples.lean`, `SmallCases.lean` | the class of hosts, the operator norm, tests |
| `DenseHost/ZeroFree/`, `Templates/` | zero-free disc, shape of the logarithm, the two formulas |
| `DenseHost/Blocks/` | the three counts in a dense host |
| `DenseHost/Switch/`, `Existence/`, `Inclusion/` | switchings, existence of factors, subgraph counts in random factors |
| `DenseHost/Reference/`, `Norm/` | reference values, the lower and upper bounds |
| `OneFactorizations/` | unmodified copies of the files of the library for the complete graph which are used (see [`NOTICE`](NOTICE)) |

Section and lemma numbers in comments refer to the article or to its first draft and need not coincide with the article.

## Use of AI tools

This work relies heavily on AI systems. The first ideas of the text come from Astra 6.3. The formalization was done with
Claude (Anthropic; the models Opus 5.6 and Sonnet 5.6, used through Claude Code). The declaration in the article describes
how the written text was produced. The author directed the work. The statements above have been checked by the Lean
kernel.

## License

The content of this folder is released under the Apache License 2.0; see [`LICENSE`](LICENSE).
