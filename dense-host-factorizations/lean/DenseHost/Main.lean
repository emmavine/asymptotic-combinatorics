module

public import DenseHost.Templates.PartIIFinal
public import DenseHost.CorollaryB
public import DenseHost.Typical

@[expose] public section

/-!
# The theorems

`DenseHost.mainStatement` (Theorem A) is proved in `Templates/PartIIFinal.lean`, `DenseHost.corollaryB` in
`CorollaryB.lean`. The theorem on typical graphs, proved in `Typical.lean` with the objects of the library for the complete
graph, is restated here with the definitions of `Statement.lean`.
-/

namespace DenseHost

open Finset Filter OneFactorizations
open scoped Classical

/-- Theorem A: the number of ordered one-factorizations of a dense pseudorandom regular graph. -/
theorem mainStatement : MainStatement := Templates.mainStatement

/-- Theorem C: the number of ordered one-factorizations of almost every regular graph. -/
theorem typicalGraphs : TypicalGraphs := by
  intro ε hε
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (typical_col ε hε)
  refine ⟨n₀, fun n hn g h1 h2 => ?_⟩
  simp only [numOrdered_eq, prodPM_eq, regularGraphs_eq]
  exact h n hn g h1 h2

end DenseHost
