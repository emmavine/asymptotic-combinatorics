module

public import RandomAssignment.LocalRule.Final
public import RandomAssignment.CompleteGraph.Main

/-!
# Theorem 1, without any hypothesis
-/

@[expose] public section

namespace RandomAssignment

/-- `d C(G) / n → π² / 6`, in every `L^p` and with exponentially small deviation
probabilities, uniformly over all `d`-regular bipartite graphs. -/
theorem theorem_one : MainStatement := LocalRule.main completeGraphLimit

end RandomAssignment
