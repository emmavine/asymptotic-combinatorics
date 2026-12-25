module

public import Mathlib

@[expose] public section

/-!
# Factorizations of the complete graph into regular factors of bounded degree: the statements

This file uses Mathlib only. `Challenge.lean` contains the same definitions.

Let `N ≥ 2` and `d = (d_1, …, d_r)` be positive integers with `d_1 + ⋯ + d_r = N - 1` and `N d_i` even. Then `R(d)` is the
number of partitions of the edges of `K_N` into numbered spanning subgraphs `G_1, …, G_r`, `G_i` being `d_i`-regular.
With `W(s) = (s!/s^(s/2))^N`, `c = √2 e^(1/4)`, `u(s) = -1/4 + 1/(12 s)` and
`Φ(d) = c^(r-1) W(N-1) / ∏ W(d_i)`:

* **Corollary B** of the article (`TheoremA`): for every fixed `Δ`, `R(d) = Φ(d) exp((1/N) ∑ u(d_i) + o(1))`, uniformly
  over the admissible lists with all `d_i ≤ Δ`;
* a special case of Theorem A (`TheoremB`, "Theorem B" of the first version): the same when at most two degrees exceed
  `Δ`, and these are at least `N^(1/200)`.

The names `TheoremA`, `TheoremB` and the labels in the comments of `BoundedDegree/` are those of the first version of the
article. Theorem A of the article is `MixedDegree.TheoremMain`.

"Uniformly" means: `Δ` and `ε` are given first, then `N₀`, and the inequality holds for every `N ≥ N₀` and every list.
The multiplicative form `|R / (Φ exp(…)) - 1| ≤ ε` is equivalent to the `o(1)` in the exponent.
-/

namespace BoundedDegree

open Finset

/-- Every vertex of `G` has exactly `k` neighbours. -/
def IsRegular {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop := ∀ v, (G.neighborSet v).ncard = k

/-- A factorization of `K_N` of type `d`: numbered spanning subgraphs, the `i`-th one `d i`-regular, such that every pair
of distinct vertices is an edge of exactly one of them. -/
def IsFactorization (N : ℕ) {r : ℕ} (d : Fin r → ℕ) (F : Fin r → SimpleGraph (Fin N)) : Prop :=
  (∀ i, IsRegular (F i) (d i)) ∧ ∀ u v, u ≠ v → ∃! i, (F i).Adj u v

/-- `R(d)`: the number of factorizations of `K_N` of type `d`. -/
noncomputable def numFact (N : ℕ) {r : ℕ} (d : Fin r → ℕ) : ℕ :=
  Nat.card {F : Fin r → SimpleGraph (Fin N) // IsFactorization N d F}

/-- The admissible lists: positive degrees, of sum `N - 1`, with `N d_i` even. -/
structure Admissible (N : ℕ) {r : ℕ} (d : Fin r → ℕ) : Prop where
  pos : ∀ i, 0 < d i
  sum : ∑ i, d i = N - 1
  even : ∀ i, Even (N * d i)

/-- `W(s) = (s! / s^(s/2))^N`. -/
noncomputable def W (N s : ℕ) : ℝ := ((s.factorial : ℝ) / (s : ℝ) ^ ((s : ℝ) / 2)) ^ N

/-- `c = √2 e^(1/4)`. -/
noncomputable def cc : ℝ := Real.sqrt 2 * Real.exp (1 / 4)

/-- `u(s) = -1/4 + 1/(12 s)`. -/
noncomputable def uu (s : ℕ) : ℝ := -(1 / 4) + 1 / (12 * (s : ℝ))

/-- `Φ(d) = c^(r-1) W(N-1) / ∏ W(d_i)`. -/
noncomputable def Phi (N : ℕ) {r : ℕ} (d : Fin r → ℕ) : ℝ := cc ^ (r - 1) * W N (N - 1) / ∏ i, W N (d i)

/-- The main term `Φ(d) exp((1/N) ∑ u(d_i))`. -/
noncomputable def mainTerm (N : ℕ) {r : ℕ} (d : Fin r → ℕ) : ℝ :=
  Phi N d * Real.exp ((∑ i, uu (d i)) / N)

/-- Corollary B of the article, for one value of the bound `Δ`. -/
def TheoremAAt (Δ : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d → (∀ i, d i ≤ Δ) →
    |(numFact N d : ℝ) / mainTerm N d - 1| ≤ ε

/-- **Corollary B** of the article: bounded degrees. -/
def TheoremA : Prop := ∀ Δ : ℕ, TheoremAAt Δ

/-- Special case of Theorem A ("Theorem B" of the first version): at most two degrees exceed `Δ`, and these are at least `N^(1/200)`. -/
def TheoremB : Prop :=
  ∀ Δ : ℕ, ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d →
    ∀ L : Finset (Fin r), L.card ≤ 2 → (∀ i ∈ L, (N : ℝ) ^ ((1 : ℝ) / 200) ≤ d i) → (∀ i ∉ L, d i ≤ Δ) →
      |(numFact N d : ℝ) / mainTerm N d - 1| ≤ ε

/-! ## Objects used by the corollaries -/

section

open scoped Classical

noncomputable section

variable {N : ℕ}

/-- The `j`-regular graphs on `Fin N`. -/
def regs (N j : ℕ) : Finset (SimpleGraph (Fin N)) := univ.filter fun H => IsRegular H j

/-- The `a`-factors of `G`. -/
def factorsOf (G : SimpleGraph (Fin N)) (a : ℕ) : Finset (SimpleGraph (Fin N)) :=
  univ.filter fun F => F ≤ G ∧ IsRegular F a

/-- `Z_a(G)`. -/
def Zf (G : SimpleGraph (Fin N)) (a : ℕ) : ℕ := (factorsOf G a).card

/-- The mean of `f` over a finite set. -/
def avg {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

/-- `B(j,a) = c W(j) / (W(a) W(j-a))`. -/
def Bf (N j a : ℕ) : ℝ := cc * W N j / (W N a * W N (j - a))

end

end

/-! ## Corollaries C and D -/

open Filter Topology

/-- **Corollary C** (first part). `eps` is the sequence `ε_N → 0` of the article; `L` is the set of the degrees
exceeding `Δ`. -/
def CorollaryC : Prop :=
  ∀ Δ : ℕ, ∀ eps : ℕ → ℝ, Tendsto eps atTop (𝓝 0) → ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d → (r : ℝ) ≤ eps N * N →
      ∀ L : Finset (Fin r), L.card ≤ 2 → (∀ i ∈ L, Δ < d i) → (∀ i ∉ L, d i ≤ Δ) →
        (L.card = 2 → ∀ i ∈ L, (N : ℝ) ^ ((1 : ℝ) / 200) ≤ d i) →
          |(numFact N d : ℝ) / Phi N d - 1| ≤ ε

/-- **Corollary C** (second part, "the hypothesis is sharp"): along any sequence of lists covered by theorem A or B,
`R/Φ → 1` if and only if `r/N → 0`. -/
def CorollaryCSharp : Prop :=
  ∀ Δ : ℕ, ∀ (N r : ℕ → ℕ) (d : (n : ℕ) → Fin (r n) → ℕ), Tendsto N atTop atTop → (∀ n, Admissible (N n) (d n)) →
    (∀ n, ∃ L : Finset (Fin (r n)), L.card ≤ 2 ∧ (∀ i ∈ L, (N n : ℝ) ^ ((1 : ℝ) / 200) ≤ d n i) ∧
      ∀ i ∉ L, d n i ≤ Δ) →
    (Tendsto (fun n => (numFact (N n) (d n) : ℝ) / Phi (N n) (d n)) atTop (𝓝 1) ↔
      Tendsto (fun n => (r n : ℝ) / N n) atTop (𝓝 0))

/-- **Corollary D**, first statement: `E_{μ_j} Z_a = (1+o(1)) B(j,a)`. -/
def CorollaryDMean : Prop :=
  ∀ Δ : ℕ, ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a j : ℕ, 1 ≤ a → a ≤ Δ → a < j → j ≤ N - 1 →
    Even (N * a) → Even (N * j) → |avg (regs N j) (fun G => (Zf G a : ℝ)) / Bf N j a - 1| ≤ ε

/-- **Corollary D**, second statement: the lists `(a, j-a, N-1-j)`; both `R ~ Φ` and the formula of Theorem A. -/
def CorollaryDCount : Prop :=
  ∀ Δ : ℕ, ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a j : ℕ, 1 ≤ a → a ≤ Δ → a < j → j < N - 1 →
    Even (N * a) → Even (N * j) →
      |(numFact N ![a, j - a, N - 1 - j] : ℝ) / Phi N ![a, j - a, N - 1 - j] - 1| ≤ ε ∧
      |(numFact N ![a, j - a, N - 1 - j] : ℝ) / mainTerm N ![a, j - a, N - 1 - j] - 1| ≤ ε

end BoundedDegree
