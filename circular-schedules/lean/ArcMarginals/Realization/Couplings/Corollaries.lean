module

public import ArcMarginals.Realization.Couplings.Theorem
public import ArcMarginals.Realization.Landmarks.Theorem

@[expose] public section

/-!
# The couplings in the chain of steps
-/

namespace Realization

theorem stepLandmarks : StepLandmarks := Landmarks.stepLandmarks_of_nine stepCouplings

theorem realization_of_remaining_steps (hSlice : StepSlicing) (hSys : StepSystemAssembly)
    (hOne : StepOneClass) (hRed : StepReduction) : RealizationTheorem :=
  Landmarks.realization_of_steps_nine hSlice stepCouplings hSys hOne hRed

end Realization
