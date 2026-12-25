module

public import HyperTours.Prob.LocalRuleProof
public import HyperTours.Prob.PricesProof
public import HyperTours.Prob.CompletionStepProof
public import HyperTours.Layer.LayerStep
public import HyperTours.Join.Switching
public import HyperTours.Join.TourJoinMain
public import HyperTours.Join.Contacts
public import HyperTours.Join.FewStepTheorem
public import HyperTours.Join.Gaussian
public import HyperTours.Join.FreshStep
public import HyperTours.Join.ConcentrationStep

/-!
# Theorem 1, without hypotheses
-/

@[expose] public section

namespace HyperTours

/-- **Theorem 1** (random link tours of the hypercube): convergence in `L^p` and concentration. -/
theorem theorem1 : HypercubeLimit ∧ HypercubeConcentration :=
  theorem1_of_named localRule prices Join.contacts Join.switching Join.tourJoin
    Join.gaussianConcentration completionStep Layer.layerStep Join.fewStep Join.freshStep
    Join.concentrationStep

end HyperTours
