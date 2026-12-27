# The number of Hamiltonian decompositions of the complete bipartite graph

Formal proofs, in Lean 4 with Mathlib, of the two results of the article below.

**What is proved.** `HamBip.mainTheorem : HamBip.MainTheorem`, without hypotheses, with the axioms `propext`,
`Classical.choice`, `Quot.sound`. For a uniformly random Latin square of order `n`, any `⌊n/2⌋` given disjoint pairs of
rows are all Hamiltonian with probability `(1 + o(1)) (e/n)^⌊n/2⌋`, uniformly in the pairs. The number of Hamiltonian
decompositions of `K_{n,n}` (sets of `⌊n/2⌋` Hamilton cycles without common edge) is
`(1 + o(1)) L_n / ⌊n/2⌋! (e/(2n))^⌊n/2⌋`, where `L_n` is the number of Latin squares.

**Also proved.** `numHamPairs_std`: the exact relation between the two numbers, for `n ≥ 2`. `numHamDecomp_small`: 1, 6,
36, 5760 decompositions for `n = 2, 3, 4, 5`.

**What is not proved.** No rate of convergence and no explicit threshold. No asymptotic formula for `L_n`. The values for
`n ≥ 6` in the paper come from programs. The formal proof is not a transcription of the paper. Mathlib is used as compiled;
no human expert has checked the comparison of the statement with the paper.

## Article

Emma Vine, *The number of Hamiltonian decompositions of the complete bipartite graph*
([`../article/hamilton-bipartite.pdf`](../article/hamilton-bipartite.pdf)). DOI: [doi:10.5281/zenodo.25696803](https://doi.org/10.5281/zenodo.25696803).

## The statements

The file to read is [`Challenge.lean`](Challenge.lean). It imports only Mathlib. Its three `sorry` are intentional: they
are the statements to be proved. The proofs, with the same names, are reached through [`Solution.lean`](Solution.lean).
[`comparator.json`](comparator.json) describes this pair for Comparator. [`formalization.yaml`](formalization.yaml)
records sources, authorship, use of AI and review status.

## Audit

A separate AI agent, which had written no part of the formal proof, audited the working files and compared the formal
statement with the text of the results. It did not work on this folder. No human has reviewed the proof.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (the Lean version manager) and git. The versions are fixed by
`lean-toolchain` (Lean 4.36.0) and `lake-manifest.json` (Mathlib v4.36.0). Run in this folder:

```bash
lake exe cache get     # downloads the compiled files of Mathlib
bash check.sh          # builds everything, then checks the statements and the axioms
```

The build takes a few hours on a desktop computer. On Windows, run `check.sh` in Git Bash. It has to end with
`== All checks passed`. A stronger check submits the compiled code to the kernel once more:

```bash
bash scripts/kernel_check.sh
```

## Contents

`HamBip/` contains the proofs of this work. The other folders are copies of files of our earlier formal proofs; see
[`NOTICE`](NOTICE).

## Use of AI tools

This work relies heavily on AI systems. The theorem and its proof are due to Claude Opus 5.6 (Anthropic), used through
Claude Code, except for what is credited to others in the article. The formal proof was written by AI agents (Claude Opus
5.6 and Claude Sonnet 5.6) and audited by a separate one. The author directed the work.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
