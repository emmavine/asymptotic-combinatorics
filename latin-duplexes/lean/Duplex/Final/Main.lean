module

public import Duplex.Initial.Main

@[expose] public section

/-!
# Duplexes in all large Latin squares

The statement is `MainTheorem`, in `Duplex.Statement`: there is a number `n₀` such that every Latin square of order at least `n₀` has a set
of cells which meets each row, each column and each symbol exactly twice.
-/

namespace Duplex.Final

/-- **Every Latin square of sufficiently large order has a duplex.** -/
theorem main : MainTheorem :=
  main_of_parts Duplex.Initial.patches fun _ _ _ _ hN ht0 ht hc hδ => lawInputs hN ht0 ht hc hδ

end Duplex.Final
