module

public import CircularSchedules.Assembly
public import CircularSchedules.Degrees.Main

/-! # The five theorems of `Statement.lean`, without hypothesis -/

@[expose] public section

namespace CircularSchedules

theorem main : TheoremDegrees ∧ TheoremSpectrum ∧ TheoremCircle ∧ TheoremGrouping ∧ TheoremCount :=
  main_of_degrees Degrees.theoremDegrees

theorem theoremDegrees : TheoremDegrees := main.1
theorem theoremSpectrum : TheoremSpectrum := main.2.1
theorem theoremCircle : TheoremCircle := main.2.2.1
theorem theoremGrouping : TheoremGrouping := main.2.2.2.1
theorem theoremCount : TheoremCount := main.2.2.2.2

end CircularSchedules
