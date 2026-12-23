module

public import OneFactorizations.SparseFormula

@[expose] public section

/-!
# The assumed theorem

The only result used without proof: the enumeration of regular graphs of Liebenau and Wormald.
-/

namespace OneFactorizations.RegularGraphs

open Finset
open scoped Classical

noncomputable section

/-- The main term of the number of `d`-regular graphs on `N` vertices, with `mu = d/(N-1)`:
`sqrt 2 * e^{1/4} * (mu^mu (1-mu)^{1-mu})^{N(N-1)/2} * binom(N-1, d)^N`. -/
def regMain (N d : ℕ) : ℝ :=
  Real.sqrt 2 * Real.exp (1 / 4) *
    (((d : ℝ) / ((N : ℝ) - 1)) ^ ((d : ℝ) / ((N : ℝ) - 1)) *
      (1 - (d : ℝ) / ((N : ℝ) - 1)) ^ (1 - (d : ℝ) / ((N : ℝ) - 1))) ^ (N.choose 2) *
    ((N - 1).choose d : ℝ) ^ N

/-- **Liebenau-Wormald, Corollary 1.5 (McKay-Wormald conjecture), regular case.**

A. Liebenau, N. Wormald, *Asymptotic enumeration of graphs by degree sequence, and the degree
sequence of a random graph*, J. Eur. Math. Soc. 26 (2024), 1-40, DOI 10.4171/JEMS/1355,
Corollary 1.5: "Conjectures 1.2 and 1.3 and Proposition 1.1 are all true". Conjecture 1.2, for a
constant degree sequence `d`: if `n min{d, n-d-1} -> infinity` and `n d` is even, then the number of
`d`-regular graphs on `n` labelled vertices is equivalent to
`sqrt 2 * e^{1/4} * (mu^mu (1-mu)^{1-mu})^{n(n-1)/2} * binom(n-1, d)^n`, `mu = d/(n-1)`.

Here "tends to infinity / equivalent" is written uniformly: for every `ε` there is a threshold `M`
for `N min{d, N-d-1}`. The corollary is stated there without a separate proof; for constant degree it follows from
Theorem 1.4 of that paper together with McKay–Wormald 1990 and 1991. -/
def LiebenauWormald : Prop :=
  ∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ N d : ℕ, Even (N * d) → d ≤ N - 1 → M ≤ N * min d (N - d - 1) →
    |((regs N d).card : ℝ) / regMain N d - 1| ≤ ε

end

end OneFactorizations.RegularGraphs
