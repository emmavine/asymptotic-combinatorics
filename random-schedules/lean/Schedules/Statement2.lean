module

public import Schedules.Statement
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Statements: unions of a fixed number of rounds

A combinatorial form of the theorem of the article on unions of rounds (questions of Dotan and Linial, Section 4.4.1).
Edge expansion replaces the bounds on the eigenvalues of the adjacency matrix, which are NOT stated here.
-/

@[expose] public section

namespace Schedules

open Sequential Filter Finset
open scoped Topology

variable {N : ℕ}

/-- The union of the colours of `D`: `u` and `v` are joined when one of these rounds matches them. -/
def unionGraph (F : Fin (N - 1) → Equiv.Perm (Fin N)) (D : Finset (Fin (N - 1))) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun u v => ∃ c ∈ D, F c u = v

open scoped Classical in
/-- Every set `S` of at most half of the vertices has at least `h |S|` edges to its complement. -/
def IsEdgeExpander (G : SimpleGraph (Fin N)) (h : ℝ) : Prop :=
  ∀ S : Finset (Fin N), S.Nonempty → 2 * S.card ≤ N → h * S.card ≤ (G.interedges S Sᶜ).card

/-- **`r ≥ 4`.** With high probability the union of ANY `r` colours is an edge expander. -/
def TheoremUnionsExpand : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ h : ℝ, 0 < h ∧
    Tendsto (fun n : ℕ => prob (2 * n) fun F =>
      ∀ D : Finset (Fin (2 * n - 1)), D.card = r → IsEdgeExpander (unionGraph F D) h) atTop (𝓝 1)

/-- **`r = 3`.** With high probability some three colours have a disconnected union. -/
def TheoremUnionsThree : Prop :=
  Tendsto (fun n : ℕ => prob (2 * n) fun F =>
    ∃ D : Finset (Fin (2 * n - 1)), D.card = 3 ∧ ¬(unionGraph F D).Connected) atTop (𝓝 1)

/-- **Existence.** For `r ≥ 4` and all large even `N` there is a one-factorization of `K_N` all of whose unions of
`r` colours are expanders, with a constant which does not depend on `N`. -/
def TheoremUnionsExist : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ h : ℝ, 0 < h ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ F : Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n)), IsOneFactorization F ∧
      ∀ D : Finset (Fin (2 * n - 1)), D.card = r → IsEdgeExpander (unionGraph F D) h

end Schedules
