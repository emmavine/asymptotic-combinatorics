module

public import DiscrepancyKN.Statement

/-! The three matchings of `K_4`. -/

@[expose] public section


namespace DiscrepancyKN

open Finset Equiv Sequential

def k4 : Fin (4 - 1) → Perm (Fin 4) :=
  ![swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2]

example : IsOneFactorization k4 := by
  unfold IsOneFactorization IsMatching ExistsUnique
  decide

example : numPairs k4 univ univ univ = 12 := by decide
example : numPairs k4 univ {0} {0} = 0 := by decide
example : numPairs k4 univ {0, 1} {0, 1} = 2 := by decide
example : numPairs k4 {0} {0, 2} {1, 3} = 2 := by decide
example : numPairs k4 {0} {0, 1} {2, 3} = 0 := by decide

end DiscrepancyKN
