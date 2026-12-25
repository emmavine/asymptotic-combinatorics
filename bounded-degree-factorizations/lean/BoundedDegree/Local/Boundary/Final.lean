module

public import BoundedDegree.Local.Boundary.Step
public import BoundedDegree.Local.Cumulants.Main

@[expose] public section

/-!
# The local estimate from Proposition XVII with removed vertices
-/

namespace BoundedDegree.Local.Boundary

/-- **Theorem 3.2**, assuming only `BoundaryCore`. -/
theorem localEstimate_of_core (hB : ∀ L Δ : ℕ, 2000 < tau0 * (L + 1) → BoundaryCore L Δ) :
    BoundedDegree.LocalEstimate :=
  localEstimate_of_steps (localSteps_of (fun _ _ h => cStep h) hB)

end BoundedDegree.Local.Boundary
