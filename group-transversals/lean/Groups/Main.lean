module

public import Groups.Steps
public import Groups.Basic

/-!
# From the intermediate results to the theorems

`Results` lists the intermediate results. It is an explicit hypothesis in this file; `Assembly.lean` proves it (`Groups.results`).
-/

@[expose] public section

namespace Groups

structure Results : Prop where
  upper : UpperCompletion
  closing : Closing
  weights : Weights
  freedman : Freedman
  greedy : StepGreedy
  networks : Networks
  dense : StepDense
  sparse : StepSparse
  rect : StepRect
  alphabet : Alphabet
  carry : StepCarry
  labels : StepLabels
  install : StepInstall
  core : StepCore
  paths : PathsAbelian
  completion : StepCompletion
  count : StepCount

variable (R : Results)

include R

theorem labels_of : Labels :=
  R.labels (R.rect (R.sparse (R.dense R.networks))) R.alphabet (R.carry R.networks)

theorem coreLower_of : CoreLower := R.core R.closing R.weights (R.greedy R.freedman) (R.install (labels_of R))

theorem completionAbelian_of : TheoremCompletionAbelian := R.completion R.upper (coreLower_of R) R.paths

theorem abelian_of : TheoremAbelian := R.count (completionAbelian_of R)

theorem cyclic_of : TheoremCyclic := cyclic_of_abelian (abelian_of R)

end Groups
