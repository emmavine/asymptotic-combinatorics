# Counting perfect rainbow matchings in one-factorizations

Lean 4 proofs of Theorems 1.1 and 6.1 in [Emma Vine's article](../article/rainbow-matchings.pdf), [doi:10.5281/zenodo.25792680](https://doi.org/10.5281/zenodo.25792680).

Start with [Challenge.lean](Challenge.lean). It imports only Mathlib and ends
with three exercises marked by `sorry`. [Solution.lean](Solution.lean) imports
the proofs under the same names. Its imports are independent of `Challenge`.

## Theorem 1.1 and its leading term

Let $n=2m$. In a one-factorization of $K_n$, the $n-1$ colours partition the
edges into perfect matchings. Write $R$ for the number of unordered perfect
matchings with distinct colours. Let $Q$ count the alternating four-cycles,
summed over unordered pairs of colours. Set

$$
A=\frac{n!}{2^m m!}\frac{(n-1)_m}{(n-1)^m},\qquad \rho=\frac{R}{A}.
$$

Here $(a)_m$ is the falling factorial. The first factor in $A$ counts all
perfect matchings. The second is the probability of distinct colours in
$m$ independent uniform draws from the palette.

The [two theorems](RainbowMatchings/Main.lean) hold uniformly over all
one-factorizations as $n$ tends to infinity through even integers.

- `RainbowMatchings.leading` gives $\rho\to e^{-1/4}$. For every
  $\varepsilon>0$, one threshold works for all these colourings.
- `RainbowMatchings.corrected` gives positive $C$ and a threshold $N$,
  both independent of the colouring, such that for every even $n\ge N$

$$
\left|\rho-e^{-1/4}
 \left(1+\frac{-1/3+Q/n^3}{n}\right)\right|\le \frac{C}{n^2}.
$$

Dividing by $e^{-1/4}$ gives the error bound inside the parentheses in
Theorem 1.1, with constant $Ce^{1/4}$.

## How the definitions count

The [definitions](RainbowMatchings/Statement.lean) use `Fin n` for the vertices
and another copy for the symbols. The extra symbol `s` marks the diagonal.
Each row of the symmetric table `χ` is a permutation, so each actual colour
occurs on exactly one edge at each vertex. Conversely a one-factorization
gives such a table by inserting the diagonal.

- `rainbowCount` filters sets of $m$ triples $(a,b,c)$ with $a<b$. The
  endpoints are disjoint, the colours are distinct and $c=\chi(a,b)$.
  The $2m=n$ endpoints cover all vertices. Each matching occurs once.
- `cycles` sums over four distinct vertices in the order $a,b,v,u$.
  Opposite edges must have equal colours. Adjacent edges have different
  colours by row injectivity. Four starting points and two directions
  give eight traversals per cycle, explaining the divisor eight.
- `reference` is $A$, and `ratio` is $\rho$. The division is over the reals.

## Theorem 6.1 at every fixed order

[`RainbowMatchings.all_orders`](RainbowMatchings/Complete.lean) gives an
expansion to arbitrary fixed order. It also bounds the coefficients in
the exponent. The [signed weights](RainbowMatchings/Coefficients.lean)
assign a triple $e=(a,b,c)$ with $a<b$ and $c\ne s$ the value

$$
\tau(e)=\frac{1}{n}\left(\mathbf{1}_{\chi(a,b)=c}-\frac{1}{n-1}\right).
$$

The definition `t` is zero on the diagonal and for the extra symbol.
The function `wt` applies it to a triple. The sum `b` of the products of
weights over compatible sets of $j$ triples gives $b_j$. The colour
in a triple can differ from the actual edge colour at this stage.

The [series definitions](RainbowMatchings/Orders/Statement.lean) use

$$
w_i=[u^i]\log\left(\sum_{j=0}^{m} b_j u^j\right),\qquad
P_r(j)=[z^r]\prod_{k=0}^{j-1}
  \frac{1-z}{(1-(2k+1)z)(1-(k+1)z)}.
$$

Here `packingSeries` ends at $m$. The logarithm in `logWeight` is formal.
The predicate `Multipliers` specifies one family of real polynomials
$P_r$ by the coefficients of `multiplierSeries` at every nonnegative
integer $j$ and requires $\deg P_r\le 2r$.

Write $E=u\,\mathrm d/\mathrm du$ and
$F_h(u)=\exp(\sum_{i=2}^{4h+2} w_i u^i)$. In Lean, `euler` is $E$,
`profile` is $F_h$, `eulerValue` computes $(P_r(E) F_h)(1)$ and
`expansion` sums the weighted values. The proposition `AllOrders`
chooses the polynomials before the precision $h$. For each integer
$h\ge0$ a **single** $C>0$ and threshold $N$ work for all even
$n\ge N$ and all one-factorizations in both inequalities

$$
 |w_i|\le \frac{C}{n^{\lceil(i-2)/4\rceil}}
 \quad(2\le i\le 4h+2),\qquad
 \left|\rho-\sum_{r=0}^h n^{-r}(P_r(E)F_h)(1)\right|
 \le \frac{C}{n^{h+1}}.
$$

For $i\ge2$ natural division `(i+1)/4` gives the required ceiling.
At $h=0$ only $w_2$ enters the exponential. The coefficients $w_i$
may depend on $n$ and on the colouring.

## Proof map and scope

The [coefficient identity](RainbowMatchings/Normalize/Finite.lean) recovers
the normalized count at one. A [circle estimate](RainbowMatchings/Circle/Decay.lean)
and a [finite roots-of-unity filter](RainbowMatchings/Tail/Filter.lean)
give the [uniform tail bound](RainbowMatchings/Tail/Conclusion.lean).

The [recurrences](RainbowMatchings/Local/Recurrence.lean) mark vertices
and colours. Their [leading estimate](RainbowMatchings/Local/Leading.lean)
suffices for the first theorem. The [four-cycle calculation](RainbowMatchings/Local/Cycle.lean)
enters the [refined estimate](RainbowMatchings/Local/Results.lean).
The [finite equation](RainbowMatchings/Solution/Value.lean) and the
[normalization correction](RainbowMatchings/Factors/Total.lean) are
combined in the [final estimate](RainbowMatchings/Assembly/Final.lean).

For Theorem 6.1 the [first-return estimate](RainbowMatchings/Returns/Conclusion.lean)
and the [formal logarithmic derivative](RainbowMatchings/Orders/Log.lean)
control the $w_i$. A [tail estimate](RainbowMatchings/OrderTail/Conclusion.lean)
gives any fixed power of decay. The proof [constructs the polynomials](RainbowMatchings/Multiplier/Polynomials.lean)
by finite differences and [bounds the product error](RainbowMatchings/Multiplier/Conclusion.lean)
after clearing the denominators at each step. [Shifted powers](RainbowMatchings/Euler/Shift.lean)
give [Euler derivatives at one](RainbowMatchings/Euler/Conclusion.lean).
The [assembly](RainbowMatchings/Orders/Reduction.lean) gives a common
constant for both bounds.

The formal statements exclude growing $h$, the connected-graph
interpretation of the $w_i$, the detailed example following Theorem 6.1,
the comparison of the binary and cyclic schedules, and the conditional
argument in Appendix B. In particular, at $h=1$ the general bound gives
$O(1/n)$ for $w_5$ and $w_6$. The example uses a finer calculation for
$O(1/n^2)$. The proof of Theorem 1.1 is independent of that example.
The development uses the integral estimate needed for the count. It
does not separately certify every general formulation in Appendix A.
The formal statements give no explicit threshold and make no existence
claim for every $m\ge3$.

## Running the checks

Use a standalone copy of this folder with [elan](https://github.com/leanprover/elan),
Git and Bash 4 or newer. On Windows use Git Bash. The manifest and toolchain
pin Mathlib v4.36.0 and Lean 4.36.0. From this folder, run

```bash
lake exe cache get
bash check.sh
```

Allow several hours for a first build. A successful run ends with
`== All checks passed`. The three placeholder warnings from `Challenge.lean`
are expected.

1. [check.sh](check.sh) scans the proof sources and builds all four
   libraries and both interfaces. Use `bash check.sh --sources-only` for a
   source scan.
2. [CompareStatement.lean](scripts/CompareStatement.lean) reads the exercise
   module as data. It compares all three theorem types, 26 definitions,
   eight auxiliary proofs and the inductive predicate `Factorization`
   with its constructor and recursor, including the reduction rules.
   Lean shares a proof of `Nat.AtLeastTwo (1 + 1)` in the single exercise
   file and generates two copies in separate proof modules. The comparator
   checks the copies in full before identifying their names in
   `multiplierSeries`.
3. [PrintAxioms.lean](scripts/PrintAxioms.lean) checks all three results and
   reads the compiled declarations, including private bodies. The permitted
   axioms are `propext`, `Classical.choice` and `Quot.sound`. Lean generates
   an unsafe constructor tag reader for `NearTransversals.Kind`. The script
   checks its module, name, implementation link and body and rejects any
   reference to it from the proof declarations. The compiler also emits
   a partial recursion helper for `RainbowMatchings.Euler.value`. The
   script verifies its type and body, the safe structural recursion of
   its parent and the absence of calls from any other declaration.

The workflow builds [NearTransversals](NearTransversals) (117 modules),
[SteinerMatchings](SteinerMatchings) (31), [ArrayPermanents](ArrayPermanents)
(24), [RainbowMatchings](RainbowMatchings) (92) and both interfaces in one
job. For a list of the sources in the final group, run
`bash check.sh --list-stage RainbowMatchings`. To build one library at a
time from a fresh copy, run `bash check.sh --stage LIBRARY` for each of
the four names in that order. The fourth stage also builds both interfaces
and runs both checks.

After a build, `bash scripts/kernel_check.sh` optionally replays the proofs
with `leanchecker`. The five parts `--part 1/5` through `--part 5/5` each
cover 53 modules, together covering all 264 library modules and `Solution`.
Use `--list` to see modules or `--targets` to see invocation arguments.
The [script](scripts/kernel_check.sh) checks the replay inventory. The
optional workflow jobs each build their own copy of the proofs.

## Review and provenance

A separate session of Astra 6.3 independently audited the three formal
statements and found them faithful within the limits above. Local checks
recompiled six modules of `RainbowMatchings` and three supporting modules
with edited comments. They used the audited build objects for the other
255 modules. All 264 modules were compared to the audited objects, including
theorem bodies. The public workflow of this repository makes a
clean build and compares the statements and the axioms at each change. [comparator.json](comparator.json) lists
the targets and [formalization.yaml](formalization.yaml) records the
scope and review status.

## Use of artificial intelligence

The author directed the project and selected the question and results.
Astra 6.3, used through Codex, developed the original arguments. Astra 6.3 also developed the final
proofs, wrote the Lean formalization and the manuscript, and checked references. Separate sessions
of the same model were used for mathematical review and for the audit of the formal statements.
Claude Opus 5.6 (Anthropic) was used for a further literature search, a last check of the formal
statements and small edits of the text. No human expert has reviewed the proofs.

## License

The [Apache License 2.0](LICENSE) and [NOTICE](NOTICE) give the licence
terms and the attributions for adapted code.
