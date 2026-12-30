module

public import PerfectCovers.Multiplicities.Comparison
public import PerfectCovers.Multiplicities.Improvement
public import PerfectCovers.Multiplicities.Counting

@[expose] public section

/-! Uniform bounds on the group order and the three label supports. -/

namespace PerfectCovers.Labelling

open NearTransversals Finset
open scoped Classical

noncomputable section

theorem sizes : Sizes :=
  Multiplicity.of_steps Multiplicity.initial Multiplicity.improvement Multiplicity.counting

end

end PerfectCovers.Labelling
