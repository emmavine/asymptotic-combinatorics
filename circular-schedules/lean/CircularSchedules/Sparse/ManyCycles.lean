module

public import CircularSchedules.Steps
public import CircularSchedules.Sparse.Main

/-! # The proposition on expanders, in the form used by the assembly -/

@[expose] public section

namespace CircularSchedules

theorem manyCycles : ManyCycles := Sparse.expander_hamiltonian

end CircularSchedules
