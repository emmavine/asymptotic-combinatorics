# The number of simple designs of polynomial index

[Paper](../article/design-enumeration.pdf) · [Statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Checks](check.sh)

Emma Vine

A simple $t$-$(n,q,\lambda)$ design is a set of $q$-subsets of an $n$-set, without repetition, such that every $t$-subset
lies in exactly $\lambda$ of them. For fixed $t<q$ the theorems give the number of these designs on labelled points, up to
a relative error $O(n^{-P})$ for any fixed $P$, when $\lambda$ and $\binom{n-t}{q-t}-\lambda$ are at least a fixed positive
power of $n$ and the divisibility conditions hold. For triple systems the formula is explicit.

## Results

Write $N=\binom nt$, $M=\binom nq$, $d=\binom{n-t}{q-t}$, $p=\lambda/d$, $v=p(1-p)$, $\lambda_*=\min(\lambda,d-\lambda)$ and
$h_i=\binom ni-\binom n{i-1}$. The necessary divisibility conditions are
$\binom{q-i}{t-i}\mid\lambda\binom{n-i}{t-i}$ for $0\le i\le t$. The Gaussian factor is

$$\mathcal G=(2\pi v)^{-N/2}\,e^{MH(p)}\prod_{i=0}^t\left(\binom{q-i}{t-i}\Big/\binom{n-t-i}{q-t}\right)^{h_i/2},$$

where $H$ is the entropy with the natural logarithm. The corrections $\gamma_1,\gamma_2,\dots$ are the coefficients of a formal
logarithm of Gaussian moments, defined as in the paper.

| Paper | Statement in `Challenge` | Library |
| --- | --- | --- |
| Theorem 1.2, the number is $\mathcal G\exp(\gamma_1+\dots+\gamma_J)(1+O(n^{-P}))$ for $J>(P+t)/\alpha$ | `number_of_designs` | `DesignCount.main` |
| Theorem 1.2, $\gamma_j=O(N/\lambda_*^j)$ | `size_of_corrections` | `DesignCount.correction_bound` |
| Theorem 1.1, triple systems with $\lambda_*\ge n^{2/3+\varepsilon}$ | `number_of_triple_systems` | `DesignCount.triple_all` |
| Consequence, the logarithm of the number is $\log\mathcal G+O(N/\lambda_*^{1-\delta})$ | `log_number_of_designs` | `DesignCount.coarse_all` |
| Consequence, designs exist for these $\lambda$ | `designs_exist` | `DesignCount.existence_all` |

In each case $\lambda_*\ge n^\alpha$ with a fixed $\alpha\in(0,1)$, and the constants and the threshold for $n$ do not depend on $\lambda$.
[Challenge.lean](Challenge.lean) states the results with Mathlib alone, in the namespace `SimpleDesigns`.
[Solution.lean](Solution.lean) has the same definitions and deduces the theorems from the library.

The library also contains the determinant of the incidence matrix (Lemma 3.3, `det_gram`) and the first two corrections for
triples (Lemmas 9.2 and 9.4, `first_correction` and `second_correction`, for $n\ge12$).

## What is not proved here

* The general theorem of the paper (Theorem 2.1), with several colours, incomplete hosts and probabilities that vary with the block.
* Its consequences: prescribed degrees (Theorem 2.3), partitions of all $q$-sets into designs (Corollary 2.4),
  designs that contain or avoid given blocks (Theorem 1.4), and the construction of the probabilities (Proposition 8.1).
* Corollary 1.3, which says exactly when the Gaussian factor is enough. The two-sided bound for $\gamma_1$ is missing. Only the
  weaker estimate for the logarithm in the table above is proved.
* The constants and the thresholds for $n$ are existential. No numerical value is given.
* Bounded index, in particular Steiner systems, is not covered by the paper.
* The definition takes the real part of the coefficient that gives $\gamma_j$. The paper shows that this coefficient is real.

The formal proof has the same main steps as the paper, but it is not a line by line translation. The section on formal
verification in the paper lists the differences.

## The library

[DesignCount](DesignCount/Main.lean) has 54 modules.

1. [Statement](DesignCount/Statement.lean) contains the definitions, the statements and small examples.
2. `Basis`, `Kernel`, `KernelSize` and `Gram` treat the incidence matrix. `Inverse` and `Frame` bound its inverse.
3. `Fourier` writes the number of designs as an integral over a torus.
4. `NormalStep`, `NormalForm`, `Phase` and `Remainder` change the variables near the points where the integrand is largest.
5. `Rounding`, `Stability`, `Peak` and `Enlarge` treat the rest of the torus. `Deformation`, `Retract`, `Field`, `Scheme`, `Pointwise`,
   `Gauss`, `Torus`, `Integral`, `Estimate` and `Thresholds` estimate the integral. `Existence` and `Coarse` give the first consequences.
6. `Parameter`, `Analytic`, `Plane`, `Window`, `Polynomials`, `Asymptotic`, `Limit`, `Cumulants`, `Moments`, `Series` and `Identify` identify the
   corrections. [MainResult](DesignCount/MainResult.lean) and [CorrectionSize](DesignCount/CorrectionSize.lean) prove Theorem 1.2.
7. `Triples` and the directory `Wick` compute two corrections for triple systems.

The explicit Gaussian moments in `Wick/Quartic.lean` and the theorems `fourth_expand` and `fourth` of `Wick/Sums.lean` were
written by a program. Lean checks each of them like the others.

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

Allow about half an hour on a small machine with the Mathlib cache.

1. [Scan the sources](scripts/check_sources.py) and follow imports from
   `Solution`. All 54 modules must be reachable. Only the separate
   statements in `Challenge` contain the five deliberate `sorry` placeholders.
2. Build the library and the two entry points separately. `Challenge`
   imports only Mathlib. The proofs do not import `Challenge`.
3. [Compare the compiled declarations](scripts/CompareStatement.lean).
   The five theorem types, the 17 definitions and six generated auxiliary
   proofs must agree.
4. [Check declarations and axioms](scripts/PrintAxioms.lean), including
   private declarations. The five results use exactly `propext`,
   `Classical.choice` and `Quot.sound`.

After building, `bash scripts/kernel_check.sh` requests a separate
kernel replay of the library and `Solution`, one module at a time.
[comparator.json](comparator.json) lists the five statements.
[formalization.yaml](formalization.yaml) records the scope and provenance.

The directory [verification](../verification) contains numerical checks. No proof depends on them.

## Authorship and review

The author directed the project. Astra 6.3, used through Codex, developed the results and the proofs of the paper. Claude Opus 5.6
(Anthropic), used through Claude Code, wrote the Lean code, including the steps in which the formal proof differs.

Separate AI sessions reviewed the article and audited the formal statements. No human expert has reviewed the proofs.

## License

The Lean sources and verification tools are licensed under
[Apache 2.0](LICENSE). See [NOTICE](NOTICE) for provenance.
