module

public import GrayFine.Completion.Flow
public import GrayFine.Capacity.Proof
public import GrayFine.Count.Step
public import GrayFine.Count.Holed
public import GrayFine.Final.Layer
public import GrayFine.Contacts.Main
public import GrayFine.Cycles.Main
public import GrayFine.Room.Main
public import GrayFine.Room.Saturation
public import GrayFine.Matchings.Upper
public import GrayFine.Matchings.Bounds

/-!
# Assembly

All steps but `Gluing` are put together here; `Gluing` is supplied in `GrayFine.Main`.
-/

@[expose] public section

namespace GrayFine

theorem all_of_gluing (h : Gluing) : Statement.MainTheorem ∧ Statement.RootEstimate :=
  main_of_steps perfectMatchingUpper perfectMatchingLower holedStep capacity Contact.contacts Sat.saturation
    Rm.room completion countStep Cycles.cycleStep layerStep h finalStep upperStep

theorem main_of_gluing : Gluing → Statement.MainTheorem := fun h => (all_of_gluing h).1

theorem root_of_gluing : Gluing → Statement.RootEstimate := fun h => (all_of_gluing h).2

end GrayFine
