module

public import HyperTours.Basic

/-!
# The top-level named statements: fresh costs and assembly

The statements are proved in the folder `Join`. `FreshCovers` is Lemma 8.1 of the article, `TourJoin` is Lemma 9.1,
`GaussianConcentration` is the classical theorem used in Sections 8 and 9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace HyperTours

open Tours

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `P` is a set of edges of `G` forming vertex-disjoint paths, each with at least one edge,
which cover all vertices, and the pairs of ends of these paths are exactly `𝒬`. -/
structure IsPathCover (G : SimpleGraph V) (P 𝒬 : Finset (Sym2 V)) : Prop where
  edges : ∀ e ∈ P, e ∈ G.edgeSet
  deg : ∀ v, 1 ≤ #{e ∈ P | v ∈ e} ∧ #{e ∈ P | v ∈ e} ≤ 2
  acyclic : (SimpleGraph.fromEdgeSet (P : Set (Sym2 V))).IsAcyclic
  ends : ∀ u v, s(u, v) ∈ 𝒬 ↔ u ≠ v ∧ #{e ∈ P | u ∈ e} = 1 ∧ #{e ∈ P | v ∈ e} = 1 ∧
    (SimpleGraph.fromEdgeSet (P : Set (Sym2 V))).Reachable u v

/-- `J_D`, the least cost of a path cover with end pairs `𝒬`. -/
noncomputable def coverCost (G : SimpleGraph V) (𝒬 : Finset (Sym2 V)) (z : Sym2 V → ℝ) : ℝ :=
  leastCost (fun P => IsPathCover G P 𝒬) z

/-- **Lemma 8.1** (path covers with prescribed ends on fresh costs). The article normalises by
`d^{1/s}` with `d = D - o(D)`; the difference is absorbed in `ε`. -/
def FreshCovers : Prop :=
  ∀ (s : ℝ) (p : ℝ≥0∞) (ρ μ : Measure ℝ) (Z : ℝ), 0 < s → 1 ≤ p → p ≠ ⊤ → IsCostLaw s ρ →
    ρ (Set.Ioi Z) = 0 → IsSolution 2 s μ → ∀ ε : ℝ, 0 < ε →
      ∃ τ C : ℝ, 1 < τ ∧ 1 / s < τ ∧ 0 ≤ C ∧ ∀ᶠ D : ℕ in atTop,
        ∃ 𝒬 : Finset (Sym2 (Cube D)), (#𝒬 : ℝ) ≤ C * 2 ^ D * (D : ℝ) ^ (-τ) ∧
          (∃ P, IsPathCover (Q D) P 𝒬) ∧
          eLpNorm (fun z => scale s D * coverCost (Q D) 𝒬 z) p (cubeCosts D ρ)
            ≤ ENNReal.ofReal ((1 + ε) * (beta s μ + 2 * ε) + ε)

/-- The number of ordered copies. -/
def copies (q : ℕ) : ℕ := 4 * (2 ^ q - 1)

/-- The vertex `x` of the copy of `Q D` of index `c` inside `Q (D + m)`. -/
def inCopy {D m : ℕ} (c : Cube m) (x : Cube D) : Cube (D + m) := Fin.append x c

/-- **Lemma 9.1** (joining), for `X = Q D` and `Q_n = Q D □ Q_2 □ Q q`. -/
def TourJoin : Prop :=
  ∀ D q : ℕ, 1 ≤ D → 1 ≤ q → ∃ ord : Fin (copies q) → Cube (2 + q), Function.Injective ord ∧
    ∀ 𝒬 : Finset (Sym2 (Cube D)), (∃ P, IsPathCover (Q D) P 𝒬) →
      ∃ E : Finset (Sym2 (Cube (D + (2 + q)))),
        #E ≤ 4 * 2 ^ D + (copies q + 1) * #𝒬 ∧
        ∀ P : Fin (copies q) → Finset (Sym2 (Cube D)), (∀ k, IsPathCover (Q D) (P k) 𝒬) →
          ∃ T, IsTour (Q (D + (2 + q))) T ∧
            T ⊆ E ∪ univ.biUnion fun k => (P k).image (Sym2.map (inCopy (ord k)))

/-- Concentration of Lipschitz functions of independent standard Gaussian variables. The
article only uses it with some universal constant `c` (the sharp value is `1/2`). -/
def GaussianConcentration : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (κ : Type) [Fintype κ] (f : (κ → ℝ) → ℝ) (K : ℝ), 0 < K →
    (∀ x y, |f x - f y| ≤ K * Real.sqrt (∑ i, (x i - y i) ^ 2)) →
    Integrable f (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∀ t : ℝ, 0 ≤ t → (Measure.pi fun _ : κ => gaussianReal 0 1).real
        {x | t ≤ f x - ∫ y, f y ∂(Measure.pi fun _ : κ => gaussianReal 0 1)}
      ≤ Real.exp (-c * t ^ 2 / K ^ 2)

end HyperTours
