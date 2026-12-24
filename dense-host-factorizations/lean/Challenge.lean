module

public import Mathlib

@[expose] public section

/-!
# One-factorizations of dense pseudorandom regular graphs: the statements to read

This file imports only Mathlib. A *one-factorization* of a graph is a partition of its edges into perfect matchings; it is
*ordered* when the matchings are numbered. The vertices are labelled.

* `DenseHost.mainStatement` (Theorem A): for a `g`-regular graph `G` on `N = 2n` vertices with `g ≥ c₀ N` and
  `‖A/g - J/N‖ ≤ N^(-δ)`: (i) `Col(G) = (1 + o(1)) P_g (Z(G)/z_g)^(g-1)`; (ii) a formula for `Z(G)` up to a factor
  `1 + o(1/N)`; (iii) an explicit formula for `Col(G)` up to a factor `1 + o(1)`.
* `DenseHost.corollaryB` (Corollary B): in a uniform ordered one-factorization of such a graph, the union of the colours in
  a set `J` is close, in relative entropy, to a uniform `|J|`-regular spanning subgraph.
* `DenseHost.typicalGraphs` (Theorem C): for every degree `g` with `b ≤ g ≤ N - 1 - b`, `b = ⌊N^(1/200)⌋`, all but a
  proportion `o(1)` of the `g`-regular graphs have `(1 + o(1)) P_g` ordered one-factorizations.

The three `sorry` are intentional: these are the statements to be proved. They are proved under the same names in
`DenseHost/Main.lean` and `DenseHost/CorollaryB.lean`, imported by `Solution.lean`, with the same definitions
(`DenseHost/Statement.lean`). No rate of convergence and no explicit threshold is stated.
-/

namespace DenseHost

open Finset Matrix
open scoped Classical

noncomputable section

/-! ## The objects counted -/

/-- A graph which is a perfect matching: every vertex has exactly one neighbour. -/
def IsPerfectMatchingGraph {V : Type*} (M : SimpleGraph V) : Prop := ∀ v, ∃! w, M.Adj v w

/-- The number of perfect matchings of `G`. -/
def numPM {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {M : SimpleGraph V // IsPerfectMatchingGraph M ∧ M ≤ G}

/-- The number of ordered partitions of the edges of `G` into `g` perfect matchings: `g` numbered perfect matchings
contained in `G` such that every edge of `G` belongs to exactly one of them. -/
def numOrdered {V : Type*} (G : SimpleGraph V) (g : ℕ) : ℕ :=
  Nat.card {F : Fin g → SimpleGraph V //
    (∀ i, IsPerfectMatchingGraph (F i) ∧ F i ≤ G) ∧ ∀ u v, G.Adj u v → ∃! i, (F i).Adj u v}

/-! ## The hosts -/

variable {N : ℕ}

/-- Every vertex has exactly `g` neighbours. -/
def IsRegular (G : SimpleGraph (Fin N)) (g : ℕ) : Prop := ∀ v, (univ.filter (G.Adj v)).card = g

/-- The adjacency matrix. -/
def adj (G : SimpleGraph (Fin N)) : Matrix (Fin N) (Fin N) ℝ := of fun u v => if G.Adj u v then 1 else 0

/-- `R = A/g - J/N`. -/
def centred (G : SimpleGraph (Fin N)) (g : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  of fun u v => adj G u v / g - 1 / N

/-- The operator norm of a matrix on the Euclidean space `ℝ^N`. -/
def opNorm (M : Matrix (Fin N) (Fin N) ℝ) : ℝ := ‖toEuclideanCLM (n := Fin N) (𝕜 := ℝ) M‖

/-- The class of hosts: `g`-regular, `g ≥ c₀ N`, `‖A/g - J/N‖ ≤ N^(-δ)`. -/
structure IsHost (c₀ δ : ℝ) (G : SimpleGraph (Fin N)) (g : ℕ) : Prop where
  regular : IsRegular G g
  dense : c₀ * N ≤ g
  norm_le : opNorm (centred G g) ≤ (N : ℝ) ^ (-δ)

/-! ## The formula -/

/-- `q = N/g - 1`. -/
def qq (N g : ℕ) : ℝ := (N : ℝ) / g - 1

/-- `M = (J - I)/(N-1) - A/g`. -/
def Mstar (G : SimpleGraph (Fin N)) (g : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  of fun u v => (if u = v then 0 else 1) / ((N : ℝ) - 1) - adj G u v / g

/-- `γ = ∑_{l ≥ 3} tr(M^l)/(2l) - q²/(4N)`. The series converges for all hosts once `N` is large
(`summable_of_host` in `DenseHost/OpNorm.lean`), so that the value `0` which Lean gives to a divergent series plays no role. -/
def gammaStar (G : SimpleGraph (Fin N)) (g : ℕ) : ℝ :=
  (∑' l : ℕ, trace (Mstar G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ))) - qq N g ^ 2 / (4 * N)

/-- The main term `(√2 e^(1/4))^(g-1) (g!²/g^g)^n exp (-g/(6N) + (g-1) γ)`, `N = 2n`. -/
def mainTerm (n g : ℕ) (G : SimpleGraph (Fin (2 * n))) : ℝ :=
  (Real.sqrt 2 * Real.exp (1 / 4)) ^ (g - 1) * ((g.factorial : ℝ) ^ 2 / (g : ℝ) ^ g) ^ n *
    Real.exp (-(g / (6 * (2 * n : ℕ))) + ((g : ℝ) - 1) * gammaStar G g)

/-- The same formula for the number of perfect matchings:
`(N-1)!! (g/N)^n exp (1/2 + q/4 + ∑_{l ≥ 3} (-1)^l tr(R^l)/(2l) - (q² + 2q)/(6N))`. -/
def pmTerm (n g : ℕ) (G : SimpleGraph (Fin (2 * n))) : ℝ :=
  ((2 * n - 1).doubleFactorial : ℝ) * ((g : ℝ) / (2 * n : ℕ)) ^ n *
    Real.exp (1 / 2 + qq (2 * n) g / 4 +
      (∑' l : ℕ, (-1) ^ (l + 3) * trace (centred G g ^ (l + 3)) / (2 * ((l + 3 : ℕ) : ℝ))) -
      (qq (2 * n) g ^ 2 + 2 * qq (2 * n) g) / (6 * (2 * n : ℕ)))

/-! ## The reference values -/

/-- The `j`-regular graphs on `Fin N`. -/
def regularGraphs (N j : ℕ) : Finset (SimpleGraph (Fin N)) := univ.filter fun H => IsRegular H j

/-- `z_j`: the mean number of perfect matchings of a uniform `j`-regular graph on `N` vertices. -/
def meanPM (N j : ℕ) : ℝ := (∑ H ∈ regularGraphs N j, (numPM H : ℝ)) / (regularGraphs N j).card

/-- `P_j = z_1 ⋯ z_j`. -/
def prodPM (N j : ℕ) : ℝ := ∏ i ∈ Icc 1 j, meanPM N i

/-! ## The statements -/

/-- Part (i): `Col(G) = (1 + o(1)) P_g (Z(G)/z_g)^(g-1)`, uniformly over the hosts. -/
def PartI : Prop :=
  ∀ c₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 10 → ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ)
    (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g →
      |(numOrdered G g : ℝ) / (prodPM (2 * n) g * ((numPM G : ℝ) / meanPM (2 * n) g) ^ (g - 1)) - 1| ≤ ε

/-- Part (ii): `log Z(G)` is given by `pmTerm` with an error `o(1/N)`, uniformly over the hosts. -/
def PartII : Prop :=
  ∀ c₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 10 → ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ)
    (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g →
      0 < numPM G ∧ |Real.log (numPM G) - Real.log (pmTerm n g G)| ≤ ε / (2 * n : ℕ)

/-- **Part (iii)**: the number of ordered partitions into perfect matchings is `(1 + o(1)) mainTerm`, uniformly over the
hosts. -/
def PartIII : Prop :=
  ∀ c₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 10 → ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ)
    (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g →
      |(numOrdered G g : ℝ) / mainTerm n g G - 1| ≤ ε

/-- The theorem of the article. -/
def MainStatement : Prop := PartI ∧ PartII ∧ PartIII

/-! ## Unions of colours (Corollary B) -/

/-- The number of ordered one-factorizations of `G` (counted as in `numOrdered`) in which the union of the colours
in `J` is `H`, divided by the number of all of them. -/
def unionLaw {V : Type*} (G : SimpleGraph V) {g : ℕ} (J : Finset (Fin g)) (H : SimpleGraph V) : ℝ :=
  (Nat.card {F : Fin g → SimpleGraph V //
    ((∀ i, IsPerfectMatchingGraph (F i) ∧ F i ≤ G) ∧ ∀ u v, G.Adj u v → ∃! i, (F i).Adj u v) ∧ J.sup F = H} : ℝ) /
      numOrdered G g

/-- The `j`-regular spanning subgraphs of `G`. -/
def spanningRegular {N : ℕ} (G : SimpleGraph (Fin N)) (j : ℕ) : Finset (SimpleGraph (Fin N)) :=
  (regularGraphs N j).filter fun H => H ≤ G

/-- The Kullback-Leibler divergence of the law of the union from the uniform law on the `|J|`-regular spanning
subgraphs. -/
def unionKL {N g : ℕ} (G : SimpleGraph (Fin N)) (J : Finset (Fin g)) : ℝ :=
  ∑ H ∈ spanningRegular G J.card,
    unionLaw G J H * Real.log (unionLaw G J H / ((spanningRegular G J.card).card : ℝ)⁻¹)

/-- **Corollary B.** The first conjunct says that the law of the union is a probability on the `|J|`-regular spanning
subgraphs, so that `unionKL` is its relative entropy. -/
def CorollaryB : Prop :=
  ∀ c₀ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < 1 / 10 → ∃ κ₀ > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (g : ℕ) (G : SimpleGraph (Fin (2 * n))), IsHost c₀ δ G g →
      ∀ J : Finset (Fin g), ⌈((2 * n : ℕ) : ℝ) ^ κ⌉₊ ≤ J.card → J.card ≤ g - ⌈((2 * n : ℕ) : ℝ) ^ κ⌉₊ →
        ∑ H ∈ spanningRegular G J.card, unionLaw G J H = 1 ∧ |unionKL G J| ≤ ε

/-! ## Typical regular graphs (Theorem C) -/

/-- **Theorem C**: with `b = ⌊N^(1/200)⌋` and `b ≤ g ≤ N - 1 - b`, all but a proportion `o(1)` of the `g`-regular graphs
`G` on `N = 2n` vertices satisfy `Col(G) = (1 + o(1)) P_g`, uniformly in `g`. -/
def TypicalGraphs : Prop :=
  ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ g : ℕ,
    ⌊((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200)⌋₊ ≤ g → g + ⌊((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200)⌋₊ ≤ 2 * n - 1 →
      (((regularGraphs (2 * n) g).filter fun G => ε < |(numOrdered G g : ℝ) / prodPM (2 * n) g - 1|).card : ℝ) ≤
        ε * (regularGraphs (2 * n) g).card

/-! ## The theorems -/

/-- Theorem A: the number of ordered one-factorizations of a dense pseudorandom regular graph. -/
theorem mainStatement : MainStatement := by
  sorry

/-- Corollary B: unions of colours. -/
theorem corollaryB : CorollaryB := by
  sorry

/-- Theorem C: the number of ordered one-factorizations of almost every regular graph. -/
theorem typicalGraphs : TypicalGraphs := by
  sorry

end

end DenseHost
