module

public import Mathlib

@[expose] public section

/-!
# Factorizations of the complete graph into regular factors: the statements to read

This file imports only Mathlib. The four `sorry` are intentional: these are the statements to be proved. They are proved
under the same names in `LargeDegrees/Final.lean`, `CorollaryB.lean` and `FactorCount.lean`, imported by
`Solution.lean`, with the same definitions (`BoundedDegree/Statement.lean` and `LargeDegrees/Statement.lean`).

`ω : ℕ → [1, ∞)` with `ω(N) = o(log N)`. A degree is large if it is at least `N/ω(N)`, small if at most `Δ`,
intermediate if in `(Δ, N/ω(N))`.

* `TheoremA` (Theorem A of the article): `R(d) = (1+o(1)) mainTerm`, uniformly over the admissible lists in which
  (a) every degree is small or large, or (b) at most two degrees are large and the intermediate ones add up to at most
  `N^(1/100)/2`;
* `CorollaryB` (Corollary B): `R(d) = (1+o(1)) Φ(d)` for these lists when moreover `r = o(N)`;
* `TheoremP`, `TheoremPRate`: the number of `d`-factors of an `s`-regular graph whose adjacency matrix has norm at most
  `√N log N` on the vectors of zero sum. They are **weaker** than Theorem C of the article (norm at most `2 N^(3/4)`,
  error `2 N^(-1/6)`), which is not formalized.

The order of the quantifiers is: `Δ`, then the function `ω`, then `ε`, then `N₀`; `N₀` does not depend on the list.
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

/-- `B(j,a) = c W(j) / (W(a) W(j-a))`. -/
def Bf (N j a : ℕ) : ℝ := cc * W N j / (W N a * W N (j - a))

end

end

end BoundedDegree

namespace LargeDegrees

open Finset BoundedDegree

/-- `ω : ℕ → [1, ∞)` with `ω(N) = o(log N)`. -/
structure SlowFunction (ω : ℕ → ℝ) : Prop where
  one_le : ∀ N, 1 ≤ ω N
  isLittleO : ω =o[Filter.atTop] fun N : ℕ => Real.log N

variable {r : ℕ}

/-- The large colours. -/
noncomputable def large (N : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) : Finset (Fin r) :=
  univ.filter fun i => (N : ℝ) / ω N ≤ d i

/-- The intermediate colours. -/
noncomputable def inter (N Δ : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) : Finset (Fin r) :=
  univ.filter fun i => Δ < d i ∧ (d i : ℝ) < (N : ℝ) / ω N

/-- Condition (a). -/
def CondA (N Δ : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) : Prop := ∀ i, d i ≤ Δ ∨ (N : ℝ) / ω N ≤ d i

/-- Condition (b). The bound `(sum of the intermediate degrees) ≤ N^(1/100) / 2` is written `sum + sum ≤ N^(1/100)`, so
that this definition is literally that of `Challenge.lean`. -/
def CondB (N Δ : ℕ) (ω : ℕ → ℝ) (d : Fin r → ℕ) : Prop :=
  (large N ω d).card ≤ 2 ∧ ((∑ i ∈ inter N Δ ω d, d i : ℕ) : ℝ) + ((∑ i ∈ inter N Δ ω d, d i : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100)

/-- A statement about `R(d)` and the main term, uniformly over the admissible lists satisfying `C`. -/
def UniformOn (P : (ε R M : ℝ) → Prop)
    (C : ∀ (N _Δ : ℕ) (_ω : ℕ → ℝ) {r : ℕ} (_d : Fin r → ℕ), Prop) : Prop :=
  ∀ (Δ : ℕ) (ω : ℕ → ℝ), SlowFunction ω → ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : ℕ) (d : Fin r → ℕ),
    Admissible N d → C N Δ ω d → P ε (numFact N d) (mainTerm N d)

/-- `R = (1 + o(1)) M`. -/
abbrev AsympOn := UniformOn fun ε R M => |R / M - 1| ≤ ε
/-- `R ≥ (1 - o(1)) M`. -/
abbrev LowerOn := UniformOn fun ε R M => (1 - ε) * M ≤ R
/-- `R ≤ (1 + o(1)) M`. -/
abbrev UpperOn := UniformOn fun ε R M => R ≤ (1 + ε) * M

/-- **Theorem A** of the article. -/
def TheoremA : Prop := AsympOn fun N Δ ω _ d => CondA N Δ ω d ∨ CondB N Δ ω d

/-! ## Corollary B -/

open Filter Topology

/-- Corollary B of the article. -/
def CorollaryB : Prop :=
  ∀ (Δ : ℕ) (ω : ℕ → ℝ), SlowFunction ω → ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) → ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (r : ℕ) (d : Fin r → ℕ), Admissible N d → (r : ℝ) ≤ τ N * N → CondA N Δ ω d ∨ CondB N Δ ω d →
      |(numFact N d : ℝ) / Phi N d - 1| ≤ ε

/-! ## The number of factors of a regular graph -/

namespace Spectral

section

open scoped Classical

noncomputable section

variable {N : ℕ}

/-- `xᵀ A x`. -/
def quad (G : SimpleGraph (Fin N)) (x : Fin N → ℝ) : ℝ := ∑ u, ∑ v, G.adjMatrix ℝ u v * (x u * x v)

/-- `|xᵀ A x| ≤ r |x|²` on the vectors of sum zero. -/
def SpecBound (G : SimpleGraph (Fin N)) (r : ℝ) : Prop :=
  ∀ x : Fin N → ℝ, ∑ v, x v = 0 → |quad G x| ≤ r * ∑ v, x v ^ 2

end

end

end Spectral

section

open Spectral
open scoped Classical

/-- The threshold for the spectral norm: `√N log N`. -/
noncomputable def specT (N : ℕ) : ℝ := Real.sqrt N * Real.log N

/-- Theorem P. -/
def TheoremP : Prop :=
  ∀ ω : ℕ → ℝ, SlowFunction ω → ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s d : ℕ, Even (N * d) →
    (N : ℝ) / ω N ≤ d → (N : ℝ) / ω N ≤ (s : ℝ) - d →
    ∀ H : SimpleGraph (Fin N), IsRegular H s → SpecBound H (specT N) →
      |(Zf H d : ℝ) / Bf N s d - 1| ≤ ε / ω N

/-- Theorem P with a rate. -/
def TheoremPRate : Prop :=
  ∀ ω : ℕ → ℝ, SlowFunction ω → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s d : ℕ, Even (N * d) →
    (N : ℝ) / ω N ≤ d → (N : ℝ) / ω N ≤ (s : ℝ) - d →
    ∀ H : SimpleGraph (Fin N), IsRegular H s → SpecBound H (specT N) →
      |(Zf H d : ℝ) / Bf N s d - 1| ≤ (N : ℝ) ^ (-(1 / 10) : ℝ)

end

/-- Theorem A of the article: any number of large factors. -/
theorem theoremA : TheoremA := by
  sorry

/-- Corollary B: `R ~ Φ` when `r = o(N)`. -/
theorem corollaryB : CorollaryB := by
  sorry

/-- Factors of a regular graph of small spectral norm (weaker than Theorem C). -/
theorem theoremP : TheoremP := by
  sorry

/-- The same with a rate. -/
theorem theoremPRate : TheoremPRate := by
  sorry

end LargeDegrees
