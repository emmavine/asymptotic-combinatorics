module

public import Discrepancy.Statement

/-!
# Exact tests of the definitions (`n ≤ 4`)
-/

@[expose] public section


namespace Discrepancy

open Finset Equiv

/-- The cyclic square of order `n + 1`. -/
def cyc (n : ℕ) : Fin (n + 1) → Perm (Fin (n + 1)) := fun i => Equiv.addLeft i

example : numEntries (cyc 3) univ univ univ = 16 := by decide
example : numEntries (cyc 3) {0, 1} {0, 1} {0, 1} = 3 := by decide
example : numEntries (cyc 3) {0, 2} {0, 2} {1, 3} = 0 := by decide
example : numEntries (cyc 1) {0} {0} {1} = 0 := by decide
example : numEntries (cyc 2) {0} {1, 2} {1} = 1 := by decide

/-- The full box has `n²` entries: discrepancy zero. -/
theorem numEntries_univ {n : ℕ} (F : Fin n → Perm (Fin n)) : numEntries F univ univ univ = n * n := by
  unfold numEntries
  rw [filter_true_of_mem (fun _ _ => mem_univ _), card_product, card_univ, Fintype.card_fin]

end Discrepancy
