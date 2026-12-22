# Hamilton cycles in hypercubes and related graphs

Research articles by Emma Vine. The main theorem of each has a Lean 4 formalization that can be checked independently.

| Result | Article | Lean proof | Status |
|---|---|---|---|
| Every matching of the hypercube `Q_n` is contained in a Hamilton cycle, for all sufficiently large `n` (asymptotic form of a question of Ruskey and Savage, 1993) | [ruskey-savage/article](ruskey-savage/article) | [ruskey-savage/lean](ruskey-savage/lean) | Written proof complete, theorem checked by the Lean kernel. |
| The number `H_n` of cyclic binary Gray codes of length `n` satisfies `H_n^(1/2^n) = n/e + O(log n)`; count of the codes with a prescribed number of changes in each coordinate | [gray-codes/article](gray-codes/article) | [gray-codes/lean](gray-codes/lean) | Written proofs complete. The first theorem is checked by the Lean kernel, the second one is not. |

Neither of these articles has been reviewed by an independent expert yet.

Both results are asymptotic: no explicit threshold is given. The question of Ruskey and Savage remains open for smaller
dimensions beyond the cases already known in the literature.

## How to check a Lean proof

Each `lean` folder is a separate Lake project with its own `README.md`, which gives the exact statement, the commands, the time and the
memory needed. In short:

```bash
cd ruskey-savage/lean   # or gray-codes/lean
lake exe cache get   # downloads the compiled files of Mathlib
bash check.sh        # compiles everything, checks the statement and prints the axioms
```

## Use of AI tools

This work relies heavily on AI systems: Astra (versions 6.2 and 6.3) and Claude (Anthropic; mainly the models Opus 5.6 and
Sonnet 5.6, used through Claude Code). They contributed to the search for the proofs, including the main ideas, to the writing of the
articles, and to the Lean formalizations. The systems used differ from one article to another; each article gives the details. The
author directed the work.

## License

The Lean code is released under the Apache License 2.0 (see the `LICENSE` file in each `lean` folder). Part of `gray-codes/lean` is
adapted from a third-party project under the same license; see [gray-codes/lean/NOTICE](gray-codes/lean/NOTICE).
