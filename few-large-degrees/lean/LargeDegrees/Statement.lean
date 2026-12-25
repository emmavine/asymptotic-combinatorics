module

public import BoundedDegree.Statement

@[expose] public section

/-!
# Factorizations with any number of large factors: the statements

This file uses Mathlib only (through `BoundedDegree/Statement.lean`). `Challenge.lean` contains the same definitions.
`Admissible`, `numFact` (`R(d)`), `Phi`, `mainTerm = Φ(d) exp((1/N) ∑ u(d_i))`, `Zf` (`Z_d(H)`) and `Bf` (`B(s,d)`) are
those of `BoundedDegree/Statement.lean`.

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

end LargeDegrees
