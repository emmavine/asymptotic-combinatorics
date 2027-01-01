module

public import PerfectCovers.Rounding.Algebra
public import PerfectCovers.Rounding.Analysis
public import PerfectCovers.Rounding.Closure
public import PerfectCovers.Directions.Conclusion

@[expose] public section

/-! A genuine finite abelian group of representatives above a fixed half-density threshold. -/

namespace PerfectCovers.Half

open NearTransversals Finset
open scoped Classical

noncomputable section

/-- The order threshold can depend on the stationary cutoff. The catalogue
cost is fixed before that cutoff and the order are chosen. -/
theorem rounding : Rounding :=
  Round.of_steps fine_separation Round.analysis_step Round.closure_step Round.algebra_step

end

end PerfectCovers.Half
