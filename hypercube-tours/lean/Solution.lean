module

public import HyperTours.Final

/-!
# The statements of `Challenge.lean`, proved
-/

@[expose] public section

namespace HyperTours

/-- **Theorem 1, convergence** of the least cost of a tour and of a `2`-factor. -/
theorem hypercubeLimit : HypercubeLimit := theorem1.1

/-- **Theorem 1, concentration** for exponential and uniform costs. -/
theorem hypercubeConcentration : HypercubeConcentration := theorem1.2

end HyperTours
