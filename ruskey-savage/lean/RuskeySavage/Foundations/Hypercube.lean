module

public import Mathlib

@[expose] public section

/-!
# The hypercube
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gray3

open Equiv SimpleGraph

/-- The hypercube `Q_n`: two words of `n` bits are adjacent when they are at Hamming distance one. -/
def Q (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

instance (n : ℕ) : DecidableRel (Q n).Adj :=
  fun x y => inferInstanceAs (Decidable (hammingDist x y = 1))

variable {V : Type*} [Fintype V] [DecidableEq V]

end Gray3
