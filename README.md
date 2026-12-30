# Asymptotic combinatorics: Hamilton cycles, Gray codes, factorizations, Euler tours, matchings and random optimization

Research articles by Emma Vine. For all of them but two (see the table), the main theorem,
or a part of it, has a Lean 4 formalization that can be checked independently.

| Result | Article | Lean proof | Status |
|---|---|---|---|
| Every matching of the hypercube `Q_n` is contained in a Hamilton cycle, for all sufficiently large `n` (asymptotic form of a question of Ruskey and Savage, 1993) | [ruskey-savage/article](ruskey-savage/article), [doi:10.5281/zenodo.25547202](https://doi.org/10.5281/zenodo.25547202) | [ruskey-savage/lean](ruskey-savage/lean) | Written proof complete, theorem checked by the Lean kernel. |
| The number `H_n` of cyclic binary Gray codes of length `n` satisfies `H_n^(1/2^n) = n/e + O(log n)`; count of the codes with a prescribed number of changes in each coordinate | [gray-codes/article](gray-codes/article), [doi:10.5281/zenodo.25601876](https://doi.org/10.5281/zenodo.25601876) | [gray-codes/lean](gray-codes/lean) | Written proofs complete. The first theorem is checked by the Lean kernel, the second one is not. |
| Sharper form of the previous count: `H_n^(1/2^n) = n/e + O(n^(-1/10))`, so that the additive error tends to zero | [gray-second-order/article](gray-second-order/article), [doi:10.5281/zenodo.25606591](https://doi.org/10.5281/zenodo.25606591) | [gray-second-order/lean](gray-second-order/lean) | Written proof complete, theorem checked by the Lean kernel, without any hypothesis. |
| The independent sets of a graph can be listed cyclically, adding or removing one vertex at each step, only if as many have even as odd size. This condition is sufficient for large graphs of maximum degree at most 7, and for large bipartite graphs and line graphs of bounded degree; it is not sufficient for maximum degree 38 | [independent-sets-gray/article](independent-sets-gray/article), [doi:10.5281/zenodo.25617182](https://doi.org/10.5281/zenodo.25617182) | [independent-sets-gray/lean](independent-sets-gray/lean) | Written proofs complete. The positive results above are checked by the Lean kernel without any hypothesis, and so is the existence of arbitrarily large counterexamples of maximum degree at most 38; the explicit graph with 114 vertices is not formalized. |
| Asymptotic number of one-factorizations of the complete graph `K_{2n}` (schedules of a round-robin tournament for `2n` teams): with numbered rounds and `d = 2n - 1`, it is equivalent to `2^(n-1) e^(n/2 - 2/3) (d!^2/d^d)^n` | [one-factorizations/article](one-factorizations/article), [doi:10.5281/zenodo.25650699](https://doi.org/10.5281/zenodo.25650699) | [one-factorizations/lean](one-factorizations/lean) | Written proof of the formula complete, and checked by the Lean kernel without any hypothesis. The other results of the article use a published theorem of Gao for some degrees, and are not formalized. |
| Number of perfect matchings of `K_n` with edges of distinct colours, when the colour classes form a one-factorization: the same for all one-factorizations up to a factor `1 + O(1/n)`, with the constant `e^(-1/4)`; the first correction depends on the number of two-coloured 4-cycles; expansion to any fixed order | [rainbow-matchings/article](rainbow-matchings/article), [doi:10.5281/zenodo.25792680](https://doi.org/10.5281/zenodo.25792680) | [rainbow-matchings/lean](rainbow-matchings/lean) | Written proof complete, all these results checked by the Lean kernel, without any hypothesis. |
| For all sufficiently large orders of the form `3^a` and `4^a - 1`, the affine and projective line systems are the only Steiner triple systems with the largest number of parallel classes; for all sufficiently large `2^a`, the binary affine plane system is the only such Steiner quadruple system; asymptotic value of each maximum | [steiner-maxima/article](steiner-maxima/article), [doi:10.5281/zenodo.25798066](https://doi.org/10.5281/zenodo.25798066) | [steiner-maxima/lean](steiner-maxima/lean) | Written proof complete, all these results checked by the Lean kernel, without any hypothesis. |
| For all sufficiently large `n`, the graph of all transpositions and the bubble-sort graph on the `n!` permutations split into Hamilton cycles and at most one perfect matching (conjectures of Shi and Niu, and of Shi and Lu, for large `n`); the same for symmetric generating sets of small support and low incidence, and for Cartesian products of many connected regular graphs, such as the large powers of the Petersen graph; logarithm of the number of decompositions | [permutation-decompositions/article](permutation-decompositions/article), [doi:10.5281/zenodo.25800203](https://doi.org/10.5281/zenodo.25800203) | [permutation-decompositions/lean](permutation-decompositions/lean) | Written proof complete, all these results checked by the Lean kernel, without any hypothesis. |
| For fixed even `r`, every abelian group table has asymptotically the largest number of `r`-plexes among the Latin squares of its order; asymptotic number of `r`-plexes in the table of any group; for fixed `r` and `h >= 1`, asymptotic number of sets of `rn - h` cells with at most `r` in each row, column and symbol, the same for all Latin squares | [latin-plexes/article](latin-plexes/article), [doi:10.5281/zenodo.25805644](https://doi.org/10.5281/zenodo.25805644) | [latin-plexes/lean](latin-plexes/lean) | Written proof complete, all these results checked by the Lean kernel, without any hypothesis. |
| A polystochastic array of fixed dimension `d >= 3` and large order `n`, with a fixed fraction of its mass on entries of size `O(1/n)`, has a permanent of order `(n!)^(d-1)/n^n` when `n` is odd or `d` is even; number of perfect matchings in dense `d`-partite hypergraphs with equal codegrees; sharp second moment condition in the other parities; thresholds for mixing with the uniform array | [positive-permanents/article](positive-permanents/article), [doi:10.5281/zenodo.25805771](https://doi.org/10.5281/zenodo.25805771) | [positive-permanents/lean](positive-permanents/lean) | Written proof complete, all these results checked by the Lean kernel, without any hypothesis. |
| Uniformly random one-factorizations of `K_N` (random tournament schedules): Gaussian limit law for the number of two-coloured 4-cycles; with high probability no proper sub-one-factorization of order other than 2 and 4, and the union of any `r` rounds is an expander, for every fixed `r ≥ 4` (question of Dotan and Linial on typical one-factorizations) | [random-schedules/article](random-schedules/article), [doi:10.5281/zenodo.25650733](https://doi.org/10.5281/zenodo.25650733) | [random-schedules/lean](random-schedules/lean) | Written proofs complete. The limit law and the mean, the statements on sub-one-factorizations, two rounds in total variation, the edge expansion of the unions of `r ≥ 4` rounds and the comparison with the sequential construction are checked by the Lean kernel, without any hypothesis; the bounds for eigenvalues and the theorems on patterns and on the maximum are not formalized. |
| Almost every one-factorization of `K_N` is sequentially perfect: its rounds can be arranged in a circle so that any two consecutive rounds form a Hamilton cycle; whichever round is left out, the others can be grouped in pairs which form Hamilton cycles; logarithm of the number of circular orders | [circular-schedules/article](circular-schedules/article), [doi:10.5281/zenodo.25696785](https://doi.org/10.5281/zenodo.25696785) | [circular-schedules/lean](circular-schedules/lean) | Written proofs complete. The three theorems are checked by the Lean kernel, without any hypothesis. |
| Every `n × n × n` array with line sums one and entries between `c/n` and `κ(c)/log n` is exactly the array of probabilities `P(L(i,j) = k)` of a random Latin square, for large `n`; the same for one-factorizations of `K_N`, that is, tournament schedules with prescribed probabilities | [latin-marginals/article](latin-marginals/article), [doi:10.5281/zenodo.25642089](https://doi.org/10.5281/zenodo.25642089) | [latin-marginals/lean](latin-marginals/lean) | Written proofs complete. Both theorems are checked by the Lean kernel, without any hypothesis; the version with entropy and the results on Hamilton decompositions and on smaller entries are not formalized. |
| Every Latin square of order `n` has `((n)_k^3/(k! n^k)) exp(-k^2/(2n^2)) (1 + O(n^(-1/2)))` partial transversals of size `k`, uniformly in the square and in `k < n`; the analogous formula for the sets of `k < floor(n/3)` disjoint triples of every Steiner triple system | [near-transversals/article](near-transversals/article), [doi:10.5281/zenodo.25770847](https://doi.org/10.5281/zenodo.25770847) | [near-transversals/lean](near-transversals/lean) | Written proof complete. The two formulas, with their sharper errors, and the weighted form in dimension three are checked by the Lean kernel, without any hypothesis; the upper bounds deduced for full transversals and for matchings of the largest size are not formalized. |
| The largest number of transversals in a Latin square of order `n`, in units of `e^(-1/2) (n!)^2/n^(n-1)`, tends to `1/2` when `n = 2 mod 4` and to `1` for all other orders; squares close to the second value are close to addition tables of abelian groups, and outside the class `2 mod 4` every maximizer is such a table for large `n` | [latin-maximum/article](latin-maximum/article), [doi:10.5281/zenodo.25791231](https://doi.org/10.5281/zenodo.25791231) | [latin-maximum/lean](latin-maximum/lean) | Written proof complete, all these results checked by the Lean kernel, without any hypothesis. |
| Every large Steiner quadruple system has disjoint blocks which cover all points but at most four; for fixed `d >= 4`, every large Steiner system `S(d-1,d,n)` has at least `floor(n/d) - 1` disjoint blocks, and `floor(n/d)` when `n mod d >= 2`; asymptotic number of the matchings which leave at least three points uncovered | [steiner-matchings/article](steiner-matchings/article), [doi:10.5281/zenodo.25791386](https://doi.org/10.5281/zenodo.25791386) | [steiner-matchings/lean](steiner-matchings/lean) | Written proof complete, all these results checked by the Lean kernel, without any hypothesis. |
| The largest permanent of a nonnegative `d`-dimensional array of order `n` whose lines sum to one: for `d = 3` and `n = 2 mod 4`, arrays with entries `0` and `1/2` beat all Latin squares, by a factor which tends to `e^(1/4)`; otherwise the maximizers are tables of abelian groups for large `n`, except when `d` is odd and `n = 2 mod 4`; every large Latin hypercube of fixed dimension has a near transversal | [polystochastic-permanents/article](polystochastic-permanents/article), [doi:10.5281/zenodo.25791623](https://doi.org/10.5281/zenodo.25791623) | [polystochastic-permanents/lean](polystochastic-permanents/lean) | Written proof complete, all these results checked by the Lean kernel, without any hypothesis. |
| Intercalates (2 × 2 subsquares) of a uniformly random Latin square of order `n`: their number has mean `n(n-1)/4 + o(n)`, variance `(1/4 + o(1)) n^2`, and a Gaussian limit law (question of Kwan, Sah and Sawhney and of Kopfová, Kwan, Montgomery and Petrova; no priority claimed, see the article) | [intercalates/article](intercalates/article), [doi:10.5281/zenodo.25650598](https://doi.org/10.5281/zenodo.25650598) | [intercalates/lean](intercalates/lean) | Written proofs complete. The three main theorems, including the variance and a polynomial rate for the entropy, are checked by the Lean kernel, without any hypothesis. |
| The centred trilinear form of a uniformly random Latin square is bounded by a constant times the product of the norms; hence the discrepancy conjecture of Linial and Luria for almost every Latin square, and the analogue for random one-factorizations (no priority claimed, see the article) | [latin-trilinear-norm/article](latin-trilinear-norm/article), [doi:10.5281/zenodo.25650768](https://doi.org/10.5281/zenodo.25650768) | [latin-trilinear-norm/lean](latin-trilinear-norm/lean) | Written proofs complete. The trilinear bound, the bound for unions of rows and the discrepancy are checked by the Lean kernel, without any hypothesis and without the values of the constants; the theorem on three rows is not formalized. |
| Partitions of the multiplication table of a finite group of order `n` into `n` transversals: their number is `((1+o(1)) n/e^3)^(n^2)` when the Hall–Paige condition holds; the cells of the table can be coloured with `n` colours in this case, and with `n+2` but not `n+1` colours otherwise, for large `n` (conjectures of Besharati, Goddyn, Mahmoodian and Mortezaeefar and of Cavenagh and Kuhl, for large group tables) | [group-transversals/article](group-transversals/article), [doi:10.5281/zenodo.25669100](https://doi.org/10.5281/zenodo.25669100) | [group-transversals/lean](group-transversals/lean) | Written proofs complete. The counting theorem, the theorem on colourings and the completion theorem behind them are checked by the Lean kernel, without any hypothesis. |
| Resolutions of the lines of `PG(2d-1,2)` and of `AG(d,3)`: their number is `((1+o(1)) N/(2e^3))^(N(N-1)/6)`, where `N` is the number of points; the same for the zero-sum triples of abelian groups, with prescribed missing points | [abelian-resolutions/article](abelian-resolutions/article), [doi:10.5281/zenodo.25669021](https://doi.org/10.5281/zenodo.25669021) | [abelian-resolutions/lean](abelian-resolutions/lean) | Written proofs complete. The results on the two geometries and on zero-sum triples are checked by the Lean kernel, without any hypothesis; the general criterion and its application to Steiner triple systems with a spectral gap are not formalized. |
| Superposition of two Latin squares of order `n`, one of them with randomly permuted rows and columns: Gaussian limit law for the number of different pairs of symbols, with its variance, uniformly in the two squares; the same questions for a square and its conjugates (two questions of Bereg) | [latin-superposition/article](latin-superposition/article), [doi:10.5281/zenodo.25669168](https://doi.org/10.5281/zenodo.25669168) | [latin-superposition/lean](latin-superposition/lean) | Written proofs complete. The theorem on two fixed squares is checked by the Lean kernel, without any hypothesis; the theorems on random squares and on conjugates are not formalized in this folder. |
| Numbers of different pairs of symbols in the superpositions with a given Latin square `J` of order `n`: every integer from `n+8` to `n^2 - n^(5/3-c)`, for `c < 1/96`, occurs for large `n`; the lower end is optimal | [latin-superposition-spectrum/article](latin-superposition-spectrum/article), [doi:10.5281/zenodo.25669187](https://doi.org/10.5281/zenodo.25669187) | [latin-superposition-spectrum/lean](latin-superposition-spectrum/lean) | Written proofs complete. The theorems are checked by the Lean kernel, without any hypothesis, except the upper end `n^2 - n^(5/3-c)`, which is proved there assuming a published theorem of Kang, Kühn, Methuku and Osthus. |
| Asymptotic number of 2-factorizations of the complete graph `K_{2n+1}`: with numbered factors, it is equivalent to `e^(-35/48) 2^n ((2n+1)/π)^(n/2) e^(-3n/4) ((2n)!)^n (n!/n^n)^(2n+1)` | [two-factorizations/article](two-factorizations/article), [doi:10.5281/zenodo.25650709](https://doi.org/10.5281/zenodo.25650709) | [two-factorizations/lean](two-factorizations/lean) | Written proof complete, formula checked by the Lean kernel, without any hypothesis. |
| Asymptotic number of Hamiltonian decompositions of `K_{2n+1}`: with numbered cycles, it is equivalent to `e^(-5/12) ((2n)!)^n (n!/n^n)^(2n+1)` | [hamilton-decompositions/article](hamilton-decompositions/article), [doi:10.5281/zenodo.25650712](https://doi.org/10.5281/zenodo.25650712) | [hamilton-decompositions/lean](hamilton-decompositions/lean) | Written proof complete, formula checked by the Lean kernel, without any hypothesis. |
| Asymptotic number of Hamiltonian decompositions of the complete bipartite graph `K_{n,n}`, in terms of the number of Latin squares; equivalently, `⌊n/2⌋` given disjoint pairs of rows of a uniformly random Latin square are all Hamiltonian with probability `(1+o(1)) (e/n)^⌊n/2⌋` | [hamilton-bipartite/article](hamilton-bipartite/article), [doi:10.5281/zenodo.25696803](https://doi.org/10.5281/zenodo.25696803) | [hamilton-bipartite/lean](hamilton-bipartite/lean) | Written proofs complete. The two results are checked by the Lean kernel, without any hypothesis. |
| Number of Hamiltonian pairs of rows of a uniformly random Latin square of order `n`: mean `(e/2) n + o(√n)`, variance `(e/2 + o(1)) n`, Gaussian limit law; Gaussian or Poisson limit for the first `m` rows; Poisson limit for the pairs which contain a given row | [hamiltonian-row-pairs/article](hamiltonian-row-pairs/article), [doi:10.5281/zenodo.25696817](https://doi.org/10.5281/zenodo.25696817) | [hamiltonian-row-pairs/lean](hamiltonian-row-pairs/lean) | Written proofs complete. The three theorems are checked by the Lean kernel, without any hypothesis. |
| Number of partitions of the edges of `K_n` into a fixed number of regular spanning graphs, uniformly in the degrees (conjecture of Hasheminezhad and McKay, for a fixed number of factors) | [regular-factors/article](regular-factors/article), [doi:10.5281/zenodo.25606659](https://doi.org/10.5281/zenodo.25606659) | None | Written proof, conditional on a theorem of a preprint of Isaev and McKay (arXiv:2508.18731) which was not checked here. Not formalized. |
| Asymptotic number of partitions of the edges of `K_N` into numbered regular spanning graphs of given degrees, uniformly over the lists in which at most two degrees exceed a fixed bound, whatever their values | [bounded-degree-factorizations/article](bounded-degree-factorizations/article), [doi:10.5281/zenodo.25650704](https://doi.org/10.5281/zenodo.25650704) | [bounded-degree-factorizations/lean](bounded-degree-factorizations/lean) | Written proof complete. The main theorem and its corollaries are checked by the Lean kernel, without any hypothesis; the numerical tables are not. |
| The same asymptotic formula when every degree is at most a fixed bound or at least `N/ω(N)`, `ω(N) = o(log N)`: any number of small factors and any number of large ones; also two large factors with some factors of intermediate degree | [few-large-degrees/article](few-large-degrees/article), [doi:10.5281/zenodo.25650707](https://doi.org/10.5281/zenodo.25650707) | [few-large-degrees/lean](few-large-degrees/lean) | Written proof complete. The main theorem and its corollary are checked by the Lean kernel, without any hypothesis; the estimate for the number of `d`-factors of a graph with a spectral gap is checked in a slightly weaker form. |
| Asymptotic number of one-factorizations of dense regular graphs whose nontrivial eigenvalues are small, and of almost all regular graphs of given degree | [dense-host-factorizations/article](dense-host-factorizations/article), [doi:10.5281/zenodo.25650718](https://doi.org/10.5281/zenodo.25650718) | [dense-host-factorizations/lean](dense-host-factorizations/lean) | Written proof complete, main theorems checked by the Lean kernel, without any hypothesis. The numerical computations are not verified. |
| The edges of the odd graph `O_k` can be partitioned into Hamilton cycles and, if the degree is odd, one perfect matching, for large `k` (conjecture attributed to Biggs, 1979, for large `k`); the same for the middle levels graph and for all generalized Johnson graphs on a large ground set, except perfect matchings; logarithm of the number of these partitions | [exact-hamilton-decompositions/article](exact-hamilton-decompositions/article), [doi:10.5281/zenodo.25769140](https://doi.org/10.5281/zenodo.25769140) | [exact-hamilton-decompositions/lean](exact-hamilton-decompositions/lean) | Written proof complete. The results on all these graphs are checked by the Lean kernel, without any hypothesis; the general criterion only when the degree is at most a power of the logarithm of the number of vertices. |
| Under explicit conditions of expansion and dispersion, a doubly stochastic matrix `W` is realized by a random Hamilton cycle which uses each arc `xy` with probability exactly `W_xy`. Version 2: the same for matrices made of many blocks, with an exact criterion when each block has few passage vertices | [arc-marginals/article](arc-marginals/article), [doi:10.5281/zenodo.25628471](https://doi.org/10.5281/zenodo.25628471) | [arc-marginals/lean](arc-marginals/lean) | Written proof complete. The main theorem, the theorem for many blocks and the exact criterion are checked by the Lean kernel, without any hypothesis; the other consequences are only partly formalized. |
| The maximal entropy per tile of the tilings by ribbons of length `n` is `log2(n) + log2(e/pi) + o(1)`, for arbitrary regions and for rectangles (question of Blackburn, Chen and Kargin, 2025) | [ribbon-tilings/article](ribbon-tilings/article), [doi:10.5281/zenodo.25558896](https://doi.org/10.5281/zenodo.25558896) | [ribbon-tilings/lean](ribbon-tilings/lean) | Written proofs complete. The limits and explicit bounds are checked by the Lean kernel; the sharper error term of the appendix is not. |
| For every simple `d`-regular bipartite graph on `n + n` vertices with independent exponential edge costs of mean one, the least cost `C` of a perfect matching satisfies `dC/n → π²/6` as `d → ∞`, uniformly over the graphs (Conjecture 1 of Frieze and Johansson) | [random-assignment/article](random-assignment/article), [doi:10.5281/zenodo.25561433](https://doi.org/10.5281/zenodo.25561433) | [random-assignment/lean](random-assignment/lean) | Written proof complete; the theorem for exponential costs is checked by the Lean kernel without any hypothesis. The other results of the article are not formalized. |
| Random assignment problem with `k ≥ 3` indices and independent exponential costs: with probability tending to one, `n^(k-2)` times the least cost lies between `e^(k-2) + 1/4` and `e^(k-2) + 18` | [multi-index-assignment/article](multi-index-assignment/article), [doi:10.5281/zenodo.25601752](https://doi.org/10.5281/zenodo.25601752) | [multi-index-assignment/lean](multi-index-assignment/lean) | Written proofs complete. The two-sided bound with the constants 1/4 and 18 is checked by the Lean kernel; the sharper constants, the expectation and the other cost distributions are not. |
| Large posets of width at least `n^a`, on `n` elements: the linear extensions can be listed cyclically by exchanges of two consecutive elements if and only if there are as many even as odd ones (case of large width of a conjecture of Ruskey, 1992) | [ruskey-linear-extensions/article](ruskey-linear-extensions/article), [doi:10.5281/zenodo.25579813](https://doi.org/10.5281/zenodo.25579813) | [ruskey-linear-extensions/lean](ruskey-linear-extensions/lean) | Written proofs complete. The main theorems are checked by the Lean kernel; the corollaries on Young tableaux, on almost all posets and on permutations with a given signature are not formalized. |
| Every connected Eulerian graph of minimum degree `δ` has at least `δ - C` pairwise compatible Euler tours, for an absolute constant `C`, and the same for digraphs (conjecture of Jackson, 1987, up to an additive constant) | [compatible-euler-tours/article](compatible-euler-tours/article), [doi:10.5281/zenodo.25580117](https://doi.org/10.5281/zenodo.25580117) | [compatible-euler-tours/lean](compatible-euler-tours/lean) | Written proof complete. The existence of the tours is checked by the Lean kernel; the count of the families of tours is not formalized. The constant is enormous. |
| Expected cost of a minimum spanning tree with random edge costs: two conjectures of Frieze, Ruszinkó and Thoma (2000) | [random-spanning-trees/article](random-spanning-trees/article), [doi:10.5281/zenodo.25579907](https://doi.org/10.5281/zenodo.25579907) | [random-spanning-trees/lean](random-spanning-trees/lean) | Written proofs complete. The two conjectures are checked by the Lean kernel; the three other theorems of the article are not formalized. |
| Random tours: the least cost of a tour of `K_n`, suitably scaled, converges in `L^p` in every positive pseudo-dimension, and almost optimal tours are essentially unique | [random-tours/article](random-tours/article), [doi:10.5281/zenodo.25580049](https://doi.org/10.5281/zenodo.25580049) | [random-tours/lean](random-tours/lean) | Written proofs complete. The limit, and the equation that gives the constant, are checked by the Lean kernel; endogeny and essential uniqueness are not. A. Vázquez Velasco has independently posted a proposed proof of the limit in probability; see the article. |
| Random tours of the hypercube `Q_n`: the least cost of a Hamilton cycle with independent random edge costs, suitably scaled, has the same limit as in the complete graph | [hypercube-tours/article](hypercube-tours/article), [doi:10.5281/zenodo.25636268](https://doi.org/10.5281/zenodo.25636268) | [hypercube-tours/lean](hypercube-tours/lean) | Written proof complete. The limit theorem is checked by the Lean kernel, without any hypothesis; the essential uniqueness of almost optimal tours and the example of other graphs are not formalized. |
| Positivity of all differences of the matching numbers of random regular graphs of fixed degree (conjectures of Butera, Federbush and Pernici) | [matching-positivity/article](matching-positivity/article), [doi:10.5281/zenodo.25579974](https://doi.org/10.5281/zenodo.25579974) | [matching-positivity/lean](matching-positivity/lean) | Written proofs complete. The case of labelled bipartite graphs is checked by the Lean kernel; the other results are not formalized. |

None of these articles has been reviewed by an independent expert yet.

These results are asymptotic. Explicit bounds are given for ribbon tilings; no explicit threshold is given for the main theorems of the others. The question of Ruskey and Savage remains open for smaller
dimensions beyond the cases already known in the literature.

## How to check a Lean proof

Each `lean` folder is a separate Lake project with its own `README.md`, which gives the exact statement, the commands, the time and the
memory needed. In short:

```bash
cd ruskey-savage/lean   # or the lean folder of any other project
lake exe cache get   # downloads the compiled files of Mathlib
bash check.sh        # compiles everything, checks the statement and prints the axioms
```

## How to cite

- Emma Vine, *Every matching of a high-dimensional hypercube extends to a Hamilton cycle*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25547202](https://doi.org/10.5281/zenodo.25547202).
- Emma Vine, *Counting cyclic Gray codes with and without a prescribed spectrum*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25601876](https://doi.org/10.5281/zenodo.25601876).
- Emma Vine, *Counting cyclic Gray codes with a vanishing additive error*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25606591](https://doi.org/10.5281/zenodo.25606591).
- Emma Vine, *Gray codes for independent sets in graphs of bounded degree*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25617182](https://doi.org/10.5281/zenodo.25617182).
- Emma Vine, *An asymptotic formula for the number of one-factorizations of the complete graph*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25650699](https://doi.org/10.5281/zenodo.25650699).
- Emma Vine, *Limit theorems for uniformly random one-factorizations of the complete graph*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25650733](https://doi.org/10.5281/zenodo.25650733).
- Emma Vine, *A central limit theorem for intercalates in random Latin squares*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25650598](https://doi.org/10.5281/zenodo.25650598).
- Emma Vine, *The trilinear norm of a random Latin square*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25650768](https://doi.org/10.5281/zenodo.25650768).
- Emma Vine, *Decompositions of group tables into transversals, and their chromatic number*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25669100](https://doi.org/10.5281/zenodo.25669100).
- Emma Vine, *Counting resolutions of projective and affine geometries, and of triple systems with an abelian quotient*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25669021](https://doi.org/10.5281/zenodo.25669021).
- Emma Vine, *Superposing Latin squares at random*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25669168](https://doi.org/10.5281/zenodo.25669168).
- Emma Vine, *The numbers of pairs in superpositions with a given Latin square*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25669187](https://doi.org/10.5281/zenodo.25669187).
- Emma Vine, *Circular orders of the rounds of a random one-factorization*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25696785](https://doi.org/10.5281/zenodo.25696785).
- Emma Vine, *The number of Hamiltonian decompositions of the complete bipartite graph*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25696803](https://doi.org/10.5281/zenodo.25696803).
- Emma Vine, *Hamiltonian pairs of rows in a random Latin square*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25696817](https://doi.org/10.5281/zenodo.25696817).
- Emma Vine, *Prescribing the marginals of a random Latin square*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25642089](https://doi.org/10.5281/zenodo.25642089).
- Emma Vine, *An asymptotic formula for the number of 2-factorizations of the complete graph*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25650709](https://doi.org/10.5281/zenodo.25650709).
- Emma Vine, *An asymptotic formula for the number of Hamiltonian decompositions of the complete graph*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25650712](https://doi.org/10.5281/zenodo.25650712).
- Emma Vine, *Partitions of the complete graph into a fixed number of regular factors*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25606659](https://doi.org/10.5281/zenodo.25606659).
- Emma Vine, *Factorizations of the complete graph with at most two factors of unbounded degree*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25650704](https://doi.org/10.5281/zenodo.25650704).
- Emma Vine, *Factorizations of the complete graph into many small and a few large regular factors*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25650707](https://doi.org/10.5281/zenodo.25650707).
- Emma Vine, *One-factorizations of dense pseudorandom regular graphs: an asymptotic formula*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25650718](https://doi.org/10.5281/zenodo.25650718).
- Emma Vine, *Counting partial transversals in Latin squares and matchings in Steiner triple systems*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25770847](https://doi.org/10.5281/zenodo.25770847).
- Emma Vine, *The maximum number of transversals in a Latin square*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25791231](https://doi.org/10.5281/zenodo.25791231).
- Emma Vine, *Large matchings in Steiner systems of codimension one*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25791386](https://doi.org/10.5281/zenodo.25791386).
- Emma Vine, *The maximum permanent of a polystochastic array*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25791623](https://doi.org/10.5281/zenodo.25791623).
- Emma Vine, *Counting perfect rainbow matchings in one-factorizations*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25792680](https://doi.org/10.5281/zenodo.25792680).
- Emma Vine, *Steiner systems with the most parallel classes*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25798066](https://doi.org/10.5281/zenodo.25798066).
- Emma Vine, *Hamilton decompositions of transposition graphs and Cartesian products*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25800203](https://doi.org/10.5281/zenodo.25800203).
- Emma Vine, *Counting plexes in Latin squares*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25805644](https://doi.org/10.5281/zenodo.25805644).
- Emma Vine, *Positive permanents of polystochastic arrays with diffuse mass*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25805771](https://doi.org/10.5281/zenodo.25805771).
- Emma Vine, *Exact Hamilton decompositions of odd graphs, middle levels graphs and generalized Johnson graphs*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25769140](https://doi.org/10.5281/zenodo.25769140).
- Emma Vine, *Prescribing the arc marginals of a random Hamilton cycle*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25628471](https://doi.org/10.5281/zenodo.25628471).
- Emma Vine, *The entropy of long ribbon tilings in rectangles and in arbitrary regions*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25558896](https://doi.org/10.5281/zenodo.25558896).
- Emma Vine, *Random assignment on regular bipartite graphs*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25561433](https://doi.org/10.5281/zenodo.25561433).
- Emma Vine, *The minimum cost of a random multi-index assignment*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25601752](https://doi.org/10.5281/zenodo.25601752).
- Emma Vine, *Gray codes for the linear extensions of posets of large width*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25579813](https://doi.org/10.5281/zenodo.25579813).
- Emma Vine, *Pairwise compatible Euler tours up to an additive constant*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25580117](https://doi.org/10.5281/zenodo.25580117).
- Emma Vine, *Two conjectures on random minimum spanning trees*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25579907](https://doi.org/10.5281/zenodo.25579907).
- Emma Vine, *Random tours in every positive pseudo-dimension*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25580049](https://doi.org/10.5281/zenodo.25580049).
- Emma Vine, *Random link tours of the hypercube*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25636268](https://doi.org/10.5281/zenodo.25636268).
- Emma Vine, *Positivity of the differences of matching numbers in random regular graphs*, preprint, Zenodo, 2026,
  [doi:10.5281/zenodo.25579974](https://doi.org/10.5281/zenodo.25579974).

## Use of AI tools

This work relies heavily on AI systems: Astra (versions 6.2 and 6.3), Neon, and Claude (Anthropic; mainly the models Opus 5.6
and Sonnet 5.6, used through Claude Code). They contributed to the search for the proofs, including the main ideas, to the writing of the
articles, and to the Lean formalizations. The systems used differ from one article to another; each article gives the details. The
author directed the work.

## License

The articles are distributed under the Creative Commons Attribution 4.0 International license
([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The Lean code is released under the Apache License 2.0 (see
[`LICENSE`](LICENSE), with a copy in each `lean` folder). Parts of `gray-codes/lean`,
`gray-second-order/lean`, `arc-marginals/lean` and `intercalates/lean` are adapted from a third-party project under the same license; see
[gray-codes/lean/NOTICE](gray-codes/lean/NOTICE), [gray-second-order/lean/NOTICE](gray-second-order/lean/NOTICE) and
[arc-marginals/lean/NOTICE](arc-marginals/lean/NOTICE), and
[intercalates/lean/NOTICE](intercalates/lean/NOTICE). `intercalates/lean` and `latin-trilinear-norm/lean` contain copies of parts
of other libraries of this repository. The folders
`ruskey-linear-extensions/lean` and `compatible-euler-tours/lean` contain a copy of the Lean library of `arc-marginals`.
`independent-sets-gray/lean` contains copies of parts of the libraries of `arc-marginals` and `ruskey-linear-extensions`.
`two-factorizations/lean` and `dense-host-factorizations/lean` contain a copy of a part of the library of `one-factorizations`, and `hamilton-decompositions/lean` contains
copies of parts of both.
`latin-superposition-spectrum/lean` contains files adapted from the same third-party project, see
[latin-superposition-spectrum/lean/NOTICE](latin-superposition-spectrum/lean/NOTICE). The four folders `group-transversals/lean`,
`abelian-resolutions/lean`, `latin-superposition/lean` and `latin-superposition-spectrum/lean` contain copies of parts of other libraries of
this repository; each `NOTICE` gives the details.
The same is true for `circular-schedules/lean`, `hamilton-bipartite/lean` and `hamiltonian-row-pairs/lean`; the first and the last of them also contain
files adapted from the third-party project mentioned above, see [circular-schedules/lean/NOTICE](circular-schedules/lean/NOTICE) and
[hamiltonian-row-pairs/lean/NOTICE](hamiltonian-row-pairs/lean/NOTICE).
`exact-hamilton-decompositions/lean` contains a copy of a part of the library of `arc-marginals`, with files adapted from the same project, see
[exact-hamilton-decompositions/lean/NOTICE](exact-hamilton-decompositions/lean/NOTICE).
`latin-maximum/lean`, `steiner-matchings/lean` and `polystochastic-permanents/lean` contain copies of the library of `near-transversals`, and the last
one also copies of parts of the libraries of the other two; each `NOTICE` gives the details.
`rainbow-matchings/lean` contains copies of parts of the libraries of `near-transversals`, `steiner-matchings` and `polystochastic-permanents`.
`steiner-maxima/lean` contains copies of parts of the libraries of `near-transversals`, `latin-maximum` and `steiner-matchings`.
`permutation-decompositions/lean` contains copies of parts of the libraries of `exact-hamilton-decompositions` and `arc-marginals`.
`latin-plexes/lean` contains copies of parts of the libraries of `near-transversals` and `latin-maximum`; `positive-permanents/lean` contains copies of parts of the library of `polystochastic-permanents` and of the libraries on which it depends.
