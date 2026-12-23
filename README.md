# Asymptotic combinatorics: Hamilton cycles, Gray codes, one-factorizations, tilings and random assignment

Research articles by Emma Vine. The main theorem of each has a Lean 4 formalization that can be checked independently.

| Result | Article | Lean proof | Status |
|---|---|---|---|
| Every matching of the hypercube `Q_n` is contained in a Hamilton cycle, for all sufficiently large `n` (asymptotic form of a question of Ruskey and Savage, 1993) | [ruskey-savage/article](ruskey-savage/article), [doi:10.5281/zenodo.25547202](https://doi.org/10.5281/zenodo.25547202) | [ruskey-savage/lean](ruskey-savage/lean) | Written proof complete, theorem checked by the Lean kernel. |
| The number `H_n` of cyclic binary Gray codes of length `n` satisfies `H_n^(1/2^n) = n/e + O(log n)`; count of the codes with a prescribed number of changes in each coordinate | [gray-codes/article](gray-codes/article), [doi:10.5281/zenodo.25547340](https://doi.org/10.5281/zenodo.25547340) | [gray-codes/lean](gray-codes/lean) | Written proofs complete. The first theorem is checked by the Lean kernel, the second one is not. |
| Asymptotic number of one-factorizations of the complete graph `K_{2n}` (schedules of a round-robin tournament for `2n` teams): with numbered rounds and `d = 2n - 1`, it is equivalent to `2^(n-1) e^(n/2 - 2/3) (d!^2/d^d)^n` | [one-factorizations/article](one-factorizations/article), [doi:10.5281/zenodo.25554960](https://doi.org/10.5281/zenodo.25554960) | [one-factorizations/lean](one-factorizations/lean) | Written proof of the formula complete, and checked by the Lean kernel without any hypothesis. The other results of the article use a published theorem of Gao for some degrees, and are not formalized. |
| Under explicit conditions of expansion and dispersion, a doubly stochastic matrix `W` is realized by a random Hamilton cycle which uses each arc `xy` with probability exactly `W_xy` | [arc-marginals/article](arc-marginals/article), [doi:10.5281/zenodo.25555561](https://doi.org/10.5281/zenodo.25555561) | [arc-marginals/lean](arc-marginals/lean) | Written proof complete, main theorem checked by the Lean kernel. Its consequences are only partly formalized. |
| The maximal entropy per tile of the tilings by ribbons of length `n` is `log2(n) + log2(e/pi) + o(1)`, for arbitrary regions and for rectangles (question of Blackburn, Chen and Kargin, 2025) | [ribbon-tilings/article](ribbon-tilings/article), [doi:10.5281/zenodo.25558896](https://doi.org/10.5281/zenodo.25558896) | [ribbon-tilings/lean](ribbon-tilings/lean) | Written proofs complete. The limits and explicit bounds are checked by the Lean kernel; the sharper error term of the appendix is not. |
| For every simple `d`-regular bipartite graph on `n + n` vertices with independent exponential edge costs of mean one, the least cost `C` of a perfect matching satisfies `dC/n → π²/6` as `d → ∞`, uniformly over the graphs (Conjecture 1 of Frieze and Johansson) | [random-assignment/article](random-assignment/article), [doi:10.5281/zenodo.25561433](https://doi.org/10.5281/zenodo.25561433) | [random-assignment/lean](random-assignment/lean) | Written proof complete; the theorem for exponential costs is checked by the Lean kernel without any hypothesis. The other results of the article are not formalized. |

None of these articles has been reviewed by an independent expert yet.

These results are asymptotic. Explicit bounds are given for ribbon tilings; no explicit threshold is given for the others. The question of Ruskey and Savage remains open for smaller
dimensions beyond the cases already known in the literature.

## How to check a Lean proof

Each `lean` folder is a separate Lake project with its own `README.md`, which gives the exact statement, the commands, the time and the
memory needed. In short:

```bash
cd ruskey-savage/lean   # or gray-codes/lean, one-factorizations/lean, arc-marginals/lean, ribbon-tilings/lean, random-assignment/lean
lake exe cache get   # downloads the compiled files of Mathlib
bash check.sh        # compiles everything, checks the statement and prints the axioms
```

## How to cite

- Emma Vine, *Every matching of a high-dimensional hypercube extends to a Hamilton cycle*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25547202](https://doi.org/10.5281/zenodo.25547202).
- Emma Vine, *Counting cyclic Gray codes with and without a prescribed spectrum*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25547340](https://doi.org/10.5281/zenodo.25547340).
- Emma Vine, *An asymptotic formula for the number of one-factorizations of the complete graph*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25554960](https://doi.org/10.5281/zenodo.25554960).
- Emma Vine, *Prescribing the arc marginals of a random Hamilton cycle*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25555561](https://doi.org/10.5281/zenodo.25555561).
- Emma Vine, *The entropy of long ribbon tilings in rectangles and in arbitrary regions*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25558896](https://doi.org/10.5281/zenodo.25558896).
- Emma Vine, *Random assignment on regular bipartite graphs*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25561433](https://doi.org/10.5281/zenodo.25561433).

## Use of AI tools

This work relies heavily on AI systems: Astra (versions 6.2 and 6.3) and Claude (Anthropic; mainly the models Opus 5.6 and
Sonnet 5.6, used through Claude Code). They contributed to the search for the proofs, including the main ideas, to the writing of the
articles, and to the Lean formalizations. The systems used differ from one article to another; each article gives the details. The
author directed the work.

## License

The articles are distributed under the Creative Commons Attribution 4.0 International license
([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The Lean code is released under the Apache License 2.0 (see
[`LICENSE`](LICENSE), with a copy in each `lean` folder). Parts of `gray-codes/lean`
and `arc-marginals/lean` are adapted from a third-party project under the same license; see
[gray-codes/lean/NOTICE](gray-codes/lean/NOTICE) and [arc-marginals/lean/NOTICE](arc-marginals/lean/NOTICE).
