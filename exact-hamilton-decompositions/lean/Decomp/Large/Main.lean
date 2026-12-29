module

public import Decomp.Large.Reservoir
public import Decomp.Large.JohnsonBig

@[expose] public section

/-!
# The generalized Johnson graphs of large degree

`johnson_large_degree`: `HostCriterion` gives `JohnsonLargeDegree A` for some exponent `A`; with `johnsonTheorem_of_large`, it gives `JohnsonTheorem`.
-/

namespace Decomp.Large

/-- **The criterion in large degree**, from the criterion in polynomial degree. -/
theorem largeHost (hc : HostCriterion) : LargeHost := largeHost_of hc reservoir exhaustion

/-- **The Johnson graphs of large degree**, from the criterion in polynomial degree. -/
theorem johnson_large_degree (hc : HostCriterion) : ∃ A : ℝ, Graphs.JohnsonLargeDegree A := johnsonLarge_of (largeHost hc) johnsonBig

/-- **`JohnsonTheorem`**, from the criterion in polynomial degree. -/
theorem johnsonTheorem (hc : HostCriterion) : JohnsonTheorem := by
  obtain ⟨A, hA⟩ := johnson_large_degree hc
  exact Graphs.johnsonTheorem_of_large hc hA

end Decomp.Large
