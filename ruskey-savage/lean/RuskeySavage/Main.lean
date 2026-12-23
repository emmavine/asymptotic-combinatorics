module

public import RuskeySavage.Assembly.FromSteps
public import RuskeySavage.Grid.Extremes.Main
public import RuskeySavage.Reserve.Main
public import RuskeySavage.Flow.Main
public import RuskeySavage.Merging.Squares.Main
public import RuskeySavage.Merging.Squares.DistantSquares
public import RuskeySavage.Grid.Main
public import RuskeySavage.Paths.Opening
public import RuskeySavage.Paths.Marks.Main
public import RuskeySavage.Paths.Blocks.Main
public import RuskeySavage.Levels.Walk.TwoTargets
public import RuskeySavage.Merging.Connections.Main
public import RuskeySavage.Landmarks.Main
public import RuskeySavage.Crossing.EndTypes.Main
public import RuskeySavage.Levels.Main
public import RuskeySavage.Selection.Lists.Main
public import RuskeySavage.Crossing.Main

@[expose] public section

/-!
# The main theorem

`Combined.asymptoticRS`: every matching of the hypercube `Q_n` is contained in a Hamiltonian cycle, for all sufficiently
large `n`. All the steps of the proof are put together here. The same theorem, stated with the notions of Mathlib only, is
`RSAudit.asymptoticRuskeySavage` in `Audit/Equivalence.lean`.
-/

namespace Combined

/-- The main theorem from the crossing proposition, all other steps being proved. -/
theorem asymptoticRS_of_stepCross (cross : StepCross) : AsymptoticRS :=
  have ranks : StepRanks := Reserve.stepRanks                              -- reserve and ordering
  have grid : StepGrid := stepGrid                                         -- rounding to a grid
  have extremes : StepExtremes := Extremes.stepExtremes                    -- extreme ranks
  have interface : InterfaceT := Draw.interfaceT                           -- selection theorem
  have flow : StepFlow := Flow.stepFlow                                    -- flow after the selection
  have opening : StepOpen := stepOpen                                      -- opening
  have marks : StepMarks := stepMarks                                      -- cutting and marking
  have places : StepPlaces := stepPlaces                                   -- paths and their ends
  have types : StepTypes := stepTypes                                      -- four types of paths
  have levels : StepLevels := stepLevels                                   -- levels
  have mix : StepMix := stepMix                                            -- choice between two targets
  have paths : StepPaths := stepPaths                                      -- disjoint connections
  have candidates : StepCandidates := stepCandidates                       -- distant squares
  have skeleton : StepSkeleton := stepSkeleton_of mix candidates paths     -- landmarks connected by squares
  have landmarks : StepLandmarks := stepLandmarks                          -- reaching the landmarks
  asymptoticRS_of_ranks ranks grid extremes interface flow opening marks places cross types levels
    skeleton landmarks

/-- **Main theorem.** There is `n0` such that for all `n ≥ n0`, every matching of the hypercube `Q_n` is contained in a
Hamiltonian cycle of `Q_n`. The threshold `n0` is not explicit. -/
theorem asymptoticRS : AsymptoticRS := asymptoticRS_of_stepCross stepCross

end Combined
