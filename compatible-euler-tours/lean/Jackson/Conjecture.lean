module

public import Jackson.Statement

/-!
# Jackson's conjecture: an open statement, NOT PROVED here

This file contains only a definition, for comparison with the theorems. Nothing in this project proves it, and no other file
uses it.
-/

@[expose] public section

namespace CompatibleTours
open Ends

/-- **Open problem, not proved.** Jackson's conjecture (1987), as quoted in the abstract of H. Fleischner, A. J. W. Hilton and
B. Jackson, *On the maximum number of pairwise compatible Euler cycles*, J. Graph Theory 14 (1990), 51-63: an Eulerian graph of
minimum degree at least `2k` has `2k - 2` pairwise compatible Euler tours. The graphs are simple here (no loop, no parallel
edges), and connected. The theorem `Jackson.undirectedTheorem` gives `2k - C` tours, with a constant `C` that is not explicit. -/
def JacksonConjecture : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : Ends V E),
    (∀ e, G.tail e ≠ G.head e) → (∀ e f, s(G.tail e, G.head e) = s(G.tail f, G.head f) → e = f) → G.Connected →
    (∀ v, Even (G.degree v)) → ∀ k : ℕ, (∀ v, 2 * k ≤ G.degree v) →
    ∃ T : Fin (2 * k - 2) → G.Tour, ∀ i j, i ≠ j → (T i).Compatible (T j)

end CompatibleTours
