# Outline of the formal proof of Theorem 1.4 (one-factorizations)

> **Theorem 1.4.** For every `c > 0` there are `κ > 0` and `N₀` such that for every even `N ≥ N₀` the following holds. Let
> `w(e,j)`, for the edges `e` of `K_N` and `N-1` colours `j`, be numbers in `[c/N, κ/log N]` with sum one over the colours for
> each edge, and sum one over the edges at `v` for each vertex `v` and each colour. Then there is a random one-factorization of
> `K_N` in which `e` has the colour `j` with probability `w(e,j)`, for all `e` and `j`.

The article proves this theorem with theorems of Edmonds and of Kühn and Osthus. The formal proof
(`Marginals.Factor.factorMainTheorem`) uses neither: it depends on Mathlib only (theorems of Birkhoff and of Hall). This file is
an outline of it. It is an informal text, not checked by Lean; the propositions named below are stated exactly in
`Marginals/Factor/Steps.lean`. Section 3 of the article (Latin squares) is assumed to be known.

**Idea.** The colours are placed one after the other, as the symbols of a Latin square. Two points are new. There is no theorem of
Birkhoff for perfect matchings of `K_N`, so a random balanced bipartition is drawn first. And the graph left for the last colours is
not bipartite; the weights are changed a little, so that it is almost bipartite, and a few colours absorb the bad edges.

**Notation.** `N = 2h`. The vertices are `(i,0)` and `(i,1)`, `i < h`; the two halves are `A = {(i,0)}` and `B = {(i,1)}`, and
`(i,0)`, `(i,1)` are *twins*. An edge is *inside* if it is contained in `A` or in `B`, and *across* otherwise. For a linear form
`λ` let `|λ|_Y = Σ |λ(e,j)| Y(e,j)`.

## 1. Separation and constants

As for Latin squares, separation in finite dimension is used twice (`Duality`): it is enough to find, for every admissible `Y` with
`w/2 ≤ Y ≤ 3w/2` and every linear form `λ`, one one-factorization `F` with `λ(F) ≥ λ(Y) - |λ|_Y / 3`. Let `a₀ = min(c,1)/2`, so that
`a₀/N ≤ Y`. The constants are chosen in this order (`Constants`); they depend only on `c`:

`b ≥ 160/a₀` (an integer), `α = 1/(4b²)`, `γ = α²/1000`, `a = γ²/5`,

and then `ε, s, K, φ, θ, Λ, ω` as in Section 3.2 of the article for this `a`. The numbers `q = ⌊(N-1)/b⌋` and `m = N-1-q` are the
numbers of last and of first colours.

## 2. The last colours

Take `q` disjoint blocks of `b` colours and choose one colour in each block, independently and uniformly; these are the last colours.
Let `A(e)` be the sum of `Y(e,·)` over them. An exponential moment (with exponent `t = 4b log N`) and Markov's inequality show that
some choice satisfies `A(e) ≤ 3/b` for all `e`, and gives the last colours at most `2/b` of `|λ|_Y` (`Blocks`).

## 3. The modified weights

Let `β` be defined by `(h-1)γ + hβ = q`; then `1/b ≤ β ≤ 2/b`, much larger than `γ`. The *target* `g(e)` is `γ` for inside edges and
`β` for edges across. For the first `m` colours put

`Z(e,j) = Y(e,j) + (A(e) - g(e))/m`.

The sums of `Z(·,j)` at the vertices are still one, and `Σ_{j<m} Z(e,j) = 1 - g(e)` (`ShiftedWeight`). So an edge should remain free
after the first `m` colours with probability `g(e)`: rarely if it is inside.

## 4. Statistics and potential

Let `A_k(e) = g(e) + Σ_{k≤j<m} Z(e,j) ≥ γ`, and let `h_k(e)` be `1/A_k(e)` if `e` is free at time `k`, and `0` otherwise. The
quantities to follow are

- `Σ_u Z(xu,j) h_k(xu)` for all vertices `x` and all `j < m`, close to `1`;
- `(1/h) Σ_u h_k(xu)`, over the `u` in the half of `x`, bounded above;
- `Σ_u h_k(xu) h_k(x'u)`, over `u` in `A` and over `u` in `B`, for `x ≠ x'`, bounded below by `h/4`.

A state is *good* if all these bounds hold (structure `Good`). A vertex has only one partner in each step, so the estimates of Lemmas
3.4 and 3.5 of the article apply, and the same potential is a supermartingale (`LineStep`, `CodegreeStep`). It is tiny at the start
(`PotentialStart`), and a state of potential at most one is good (`PotentialGood`).

## 5. One draw

Let `z(e) = Z(e,k) h_k(e)` be the desired probability of `e` at time `k`. Signs `s_i ∈ {0,1}`, `i < h`, define a bipartition into the
rows `(i, s_i)` and the columns `(j, 1-s_j)`. Two vertices which are not twins are separated by exactly half of the sign vectors, and
twins always. So consider the `h × h` matrix with entries `2z` between the row `i` and the column `j ≠ i`, and `z` for `i = j`. For
all but a tiny proportion of the sign vectors its line sums are close to one and any two rows have many free columns in common. For
these signs Lemma 3.3 of the article corrects the line sums, and Birkhoff's theorem gives a random permutation, that is, a perfect
matching of `K_N`. Averaging over the good sign vectors gives a law on the perfect matchings made of free edges with
`P(e is used) = z(e) + f(e)`, where `f` is as small as in the article (`Draw`).

## 6. The value of the form

The value at time `k` is what the first `k` matchings give, plus the expected value of the other first colours, minus a bound for the
last colours. Its mean decreases very little in one step (`ValueStep`), and it stays in a bounded interval (`ValueRange`). As in the
formal proof for Latin squares, at each step one chooses a matching for which the value minus a multiple of the potential is at least
its mean. No random process is needed. The total loss is less than `|λ|_Y / 3`.

## 7. The end

After `m` colours the free edges form a `q`-regular graph. By the bounds of a good state (`EndDegrees`), every vertex has at most
`Δ ≈ 3γh/2` free inside edges, and two vertices of `A` have at least `κ' ≈ β²h/4` common neighbours in `B`. The following statement
(`Absorption`) has only inequalities between integers as hypotheses.

1. Since the graph is regular, `A` and `B` contain the same number of free edges. Pair them arbitrarily, one in `A` with one in `B`.
2. A greedy colouring divides these pairs into `T` classes of at most `R ≈ αh/16` pairs, disjoint inside each class.
3. The classes are treated one after the other. The vertices not covered by the class are matched across, by Hall's theorem: a set
   which violates Hall's condition would contradict the regularity and the common neighbours. Each class becomes a perfect matching.
4. After `T` colours no inside edge is left. The rest is regular and bipartite, so it is a union of perfect matchings (Birkhoff).
5. The `q` matchings are given to the `q` last colours. One of the `q` cyclic shifts of the names gives at least the mean value.

## Modules (`Marginals/Factor/`)

| Section | Propositions of `Steps.lean` | Proved in |
|---|---|---|
| 1 | `Duality`, `Constants` | `Separation.lean`, `Constants.lean` |
| 2 | `Blocks` | `Separation.lean` |
| 3 | `ShiftedWeight` | `Value.lean` |
| 4 | `LineStep`, `CodegreeStep`, `PotentialStart`, `PotentialGood` | `Potential.lean` |
| 5 | `Draw` | `Signs.lean`, `Draw.lean` |
| 6 | `ValueStep`, `ValueRange` | `Value.lean` |
| 7 | `EndDegrees`, `Absorption` | `Value.lean`, `AbsorptionTools.lean`, `Absorption.lean` |

`Defs.lean` contains the vocabulary, `Transport.lean` the passage from edges to ordered pairs of vertices, `Common.lean` shared facts,
`Assembly.lean` the deduction of the theorem from the propositions, and `Main.lean` the theorem.
