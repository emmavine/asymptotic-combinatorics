module

public import Resolutions.Steps
public import Resolutions.Reuse

/-!
# From the thirteen steps to the theorems

`Results` lists what remains to be proved. It is an explicit hypothesis: nothing is assumed silently. What comes from
`Groups/` (`Reuse`) is proved there.
-/

@[expose] public section

namespace Resolutions

structure Results : Prop where
  /-- step 1 -/
  upper : UpperPacking
  /-- step 2 -/
  typical : Typical
  /-- step 3 -/
  closing : StepClosing
  /-- step 4 -/
  weights : Weights
  /-- step 5 -/
  greedy : StepGreedy
  /-- step 6 -/
  wide : StepWide
  /-- step 7 -/
  moves : StepMoves
  /-- step 8, first part -/
  labels : StepLabels
  /-- step 8, second part -/
  lists : StepLists
  /-- step 9 -/
  exchanges : Exchanges
  /-- step 10 -/
  install : StepInstall
  /-- step 11 -/
  core : StepCore
  /-- step 12, first part -/
  zeroSum : StepZeroSum
  /-- step 12, second part -/
  geometries : StepGeometries

variable (R : Results)

include R

theorem lists_of : Lists :=
  R.lists (R.moves Reuse.carry) (R.labels (R.wide Reuse.rect Reuse.carry) Reuse.alphabet Reuse.carry)

theorem coreLower_of : CoreLower :=
  R.core (R.closing R.typical) R.weights (R.greedy Reuse.freedman) (R.install (lists_of R))

/-- **Theorem B**, from the lots 1 to 12. -/
theorem zeroSum_of : TheoremZeroSum := R.zeroSum R.upper (coreLower_of R) R.exchanges

/-- **Theorem A**, from the lots 1 to 12. -/
theorem geometries_of : TheoremGeometries := R.geometries (zeroSum_of R)

/-- **Corollary C**, with the step 13. -/
theorem even_of (even : StepEven) : TheoremEven := even R.upper (zeroSum_of R)

end Resolutions
