module

public import Gray.Definitions
public import Gray.Hypercube

/-!
# The number `H n` of Hamiltonian cycles of the hypercube
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gray3

open Equiv SimpleGraph CycleLists Splicing

noncomputable def H (n : ℕ) : ℕ := (hamCycleSet (Q n)).ncard

end Gray3
