module

public import Mathlib

/-!
# Positivity of the differences of matching numbers in random regular bipartite graphs

This file states the results with Mathlib only. It is the file to read. The proofs are in `Solution.lean`.

`m_i(G)` is the number of matchings with `i` edges of a finite simple graph `G`. Three statements are proved, without any
hypothesis, for every fixed degree `d ≥ 3` and graphs with `2 n` labelled vertices, `n → ∞`:

* `graphPositivity`: almost all connected `d`-regular bipartite graphs have the graph positivity property
  (conjecture of Butera, Federbush and Pernici, arXiv:1409.4549);
* `bipartiteVirialPositivity`: almost all connected `d`-regular bipartite graphs have the virial positivity property and its
  strengthened form (the bipartite case, for fixed degree, of two conjectures of the same authors, arXiv:1502.06734);
* `givenParts`: the same with strict inequalities, for the bipartite graphs with two given parts of size `n`, connected or not.

"Almost all" means that the proportion of the graphs which violate the property tends to zero. For small `n` the class of
graphs can be empty, and the quotient `0 / 0` is `0` in Lean; this does not affect the limit, see `Audit/Sanity.lean`.
-/

@[expose] public section

open Filter Topology

namespace MatchingPositivity

/-! ## Matching numbers and the three positivity properties -/

section
variable {V : Type*} [Fintype V]

/-- The number `m_i(G)` of matchings with `i` edges: sets of `i` edges, pairwise without common vertex. -/
noncomputable def matchingNumber (G : SimpleGraph V) (i : ℕ) : ℕ :=
  Set.ncard {M : Finset (Sym2 V) | (∀ e ∈ M, e ∈ G.edgeSet) ∧ M.card = i ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v, v ∈ e → v ∉ f}

/-- `D(i) = log (m_i(G) / d^i) - log (m_i(K_v) / (v-1)^i)`, where `v` is the number of vertices of `G` and `K_v` is the
complete graph on these vertices. -/
noncomputable def logRatio (G : SimpleGraph V) (d : ℕ) (i : ℕ) : ℝ :=
  Real.log (matchingNumber G i / (d : ℝ) ^ i) -
    Real.log (matchingNumber (⊤ : SimpleGraph V) i / ((Fintype.card V : ℝ) - 1) ^ i)

/-- `U(i) = - log (i! m_i(G))`. -/
noncomputable def virialU (G : SimpleGraph V) (i : ℕ) : ℝ :=
  -Real.log (i.factorial * matchingNumber G i)

/-- `U(i) - J(i) = - log (i! (n-i)! m_i(G))` with `n = ⌊v/2⌋`, used only for `i ≤ n`. -/
noncomputable def strongU (G : SimpleGraph V) (i : ℕ) : ℝ :=
  virialU G i - Real.log ((Fintype.card V / 2 - i).factorial)

/-- Graph positivity: every forward difference of `D` of order `k ≥ 0` at `i`, with `i + k ≤ v/2`, is nonnegative.
It is part of the definition that `m_i(G) > 0` for `i ≤ v/2`, so that all the logarithms are defined. -/
def GraphPositive (G : SimpleGraph V) (d : ℕ) : Prop :=
  (∀ i ≤ Fintype.card V / 2, 0 < matchingNumber G i) ∧
  ∀ k i : ℕ, i + k ≤ Fintype.card V / 2 → 0 ≤ (fwdDiff 1)^[k] (logRatio G d) i

/-- Virial positivity: all differences of `U` of order at least two are nonnegative. -/
def VirialPositive (G : SimpleGraph V) : Prop :=
  (∀ i ≤ Fintype.card V / 2, 0 < matchingNumber G i) ∧
  ∀ k i : ℕ, 2 ≤ k → i + k ≤ Fintype.card V / 2 → 0 ≤ (fwdDiff 1)^[k] (virialU G) i

/-- Strengthened virial positivity: the same for `U - J`. -/
def StrongVirialPositive (G : SimpleGraph V) : Prop :=
  (∀ i ≤ Fintype.card V / 2, 0 < matchingNumber G i) ∧
  ∀ k i : ℕ, 2 ≤ k → i + k ≤ Fintype.card V / 2 → 0 ≤ (fwdDiff 1)^[k] (strongU G) i

/-- The conclusion of Theorem 1 of the article: all the differences of order at least two of `D`, `U` and `U - J` are
positive. -/
def AllStrictlyPositive (G : SimpleGraph V) (d : ℕ) : Prop :=
  (∀ i ≤ Fintype.card V / 2, 0 < matchingNumber G i) ∧
  ∀ k i : ℕ, 2 ≤ k → i + k ≤ Fintype.card V / 2 →
    0 < (fwdDiff 1)^[k] (logRatio G d) i ∧ 0 < (fwdDiff 1)^[k] (virialU G) i ∧
      0 < (fwdDiff 1)^[k] (strongU G) i

end

/-! ## The classes of graphs -/

/-- The `d`-regular bipartite graphs with the two given parts `Fin n` and `Fin n`. -/
def biregular (n d : ℕ) : Set (SimpleGraph (Fin n ⊕ Fin n)) :=
  {G | G ≤ completeBipartiteGraph (Fin n) (Fin n) ∧ ∀ v, (G.neighborSet v).ncard = d}

/-- The connected `d`-regular bipartite graphs on `2 n` labelled vertices. -/
def connectedBipartiteRegular (n d : ℕ) : Set (SimpleGraph (Fin (2 * n))) :=
  {G | G.Connected ∧ G.IsBipartite ∧ ∀ v, (G.neighborSet v).ncard = d}

/-! ## The statements -/

/-- The graph positivity conjecture of Butera, Federbush and Pernici, for labelled graphs and every fixed degree `d ≥ 3`:
the frequency of the connected `d`-regular bipartite graphs violating graph positivity tends to zero. -/
def GraphPositivityConjecture : Prop :=
  ∀ d : ℕ, 3 ≤ d → Tendsto (fun n : ℕ =>
    ({G ∈ connectedBipartiteRegular n d | ¬ GraphPositive G d}.ncard : ℝ) /
      (connectedBipartiteRegular n d).ncard) atTop (𝓝 0)

/-- The bipartite case, for labelled graphs and every fixed degree `d ≥ 3`, of the two conjectures of the same authors on
virial positivity: the frequency of the connected `d`-regular bipartite graphs violating virial positivity or its
strengthened form tends to zero. -/
def BipartiteVirialPositivity : Prop :=
  ∀ d : ℕ, 3 ≤ d → Tendsto (fun n : ℕ =>
    ({G ∈ connectedBipartiteRegular n d | ¬ (VirialPositive G ∧ StrongVirialPositive G)}.ncard : ℝ) /
      (connectedBipartiteRegular n d).ncard) atTop (𝓝 0)

/-- Theorem 1 of the article: for every fixed `d ≥ 3`, the frequency of the `d`-regular bipartite graphs with two given
parts of size `n` for which one of the differences of order at least two is not positive tends to zero. -/
def GivenPartsTheorem : Prop :=
  ∀ d : ℕ, 3 ≤ d → Tendsto (fun n : ℕ =>
    ({G ∈ biregular n d | ¬ AllStrictlyPositive G d}.ncard : ℝ) / (biregular n d).ncard) atTop (𝓝 0)

/-! ## The theorems -/

/-- Graph positivity for almost all connected regular bipartite graphs. -/
theorem graphPositivity : GraphPositivityConjecture := by
  sorry

/-- Virial positivity and its strengthened form for almost all connected regular bipartite graphs. -/
theorem bipartiteVirialPositivity : BipartiteVirialPositivity := by
  sorry

/-- Strict positivity for almost all regular bipartite graphs with given parts. -/
theorem givenParts : GivenPartsTheorem := by
  sorry

end MatchingPositivity
