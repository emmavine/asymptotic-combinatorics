module

public import CircularSchedules.Spec.Final
public import CircularSchedules.Sparse.ManyCycles
public import CircularSchedules.Circle.Main

/-!
# Assembly

`main_of_degrees` gives the five theorems of `Statement.lean` from the theorem on the degrees alone.
-/

@[expose] public section

namespace CircularSchedules

/-- The five theorems, from `TheoremDegrees`. -/
theorem main_of_degrees (H : TheoremDegrees) :
    TheoremDegrees ∧ TheoremSpectrum ∧ TheoremCircle ∧ TheoremGrouping ∧ TheoremCount :=
  have A := Spec.spectrum_of_degrees H
  ⟨H, A, Circle.circle_of_spectrum H A manyCycles⟩

end CircularSchedules
