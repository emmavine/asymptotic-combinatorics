module

public import Superposition.Statement

/-!
# Exact tests of the definitions, orders `1` to `4`

The values were computed independently in Python (all `(n!)^2` pairs of permutations). For the order 4 the kernel checks
only some row permutations `U`: all of them at once need too much memory.
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- The cyclic square of order `n + 1`. -/
def cyc (n : ℕ) : Fin (n + 1) → Perm (Fin (n + 1)) := fun x => Equiv.addLeft x

/-- The square of the group `(Z/2)^2`. -/
def klein : Fin 4 → Perm (Fin 4) := ![1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2]

theorem klein_latin : LatinSeq.IsLatinSquare klein := by unfold LatinSeq.IsLatinSquare ExistsUnique; decide
theorem cyc3_latin : LatinSeq.IsLatinSquare (cyc 3) := by unfold LatinSeq.IsLatinSquare ExistsUnique; decide

/-- The sum of the values of `R`, and of their squares. -/
def sumR (J K : Fin n → Perm (Fin n)) : ℕ := ∑ U, ∑ V, numPairs J K U V
def sumR2 (J K : Fin n → Perm (Fin n)) : ℕ := ∑ U, ∑ V, numPairs J K U V ^ 2

example : sumR (cyc 0) (cyc 0) = 1 := by decide +kernel
example : sumR (cyc 1) (cyc 1) = 8 ∧ sumR2 (cyc 1) (cyc 1) = 16 := by decide +kernel
theorem sum3 : sumR (cyc 2) (cyc 2) = 216 ∧ sumR2 (cyc 2) (cyc 2) = 1620 := by decide +kernel

/-- The sums over `V` for a fixed `U`; they are all equal to `4! · 10`, whatever `U` is. -/
def rowSum (J K : Fin n → Perm (Fin n)) (U : Perm (Fin n)) : ℕ := ∑ V, numPairs J K U V

/-- The same for the squares. -/
def rowSum2 (J K : Fin n → Perm (Fin n)) (U : Perm (Fin n)) : ℕ := ∑ V, numPairs J K U V ^ 2

theorem row4 : rowSum klein klein 1 = 240 := by decide +kernel
example : rowSum (cyc 3) klein (swap 0 1 * swap 1 2) = 240 := by decide +kernel
example : rowSum2 klein klein 1 = 2880 := by decide +kernel
example : rowSum2 (cyc 3) klein (swap 0 1) = 2592 := by decide +kernel
example : rowSum2 (cyc 3) (cyc 3) 1 = 2624 := by decide +kernel
example : rowSum2 (cyc 3) (cyc 3) (swap 0 1) = 2448 := by decide +kernel
example : Intercalates.numIntercalates klein = 12 ∧ Intercalates.numIntercalates (cyc 3) = 4 := by decide +kernel

theorem meanR_eq (J K : Fin n → Perm (Fin n)) : meanR J K = (sumR J K : ℝ) / (n.factorial : ℝ) ^ 2 := by
  unfold meanR average sumR; push_cast; rfl

/-- `E R = 6` for the cyclic squares of order 3 and `10` for `(Z/2)^2`, as in `TheoremMean`. -/
example : meanR (cyc 2) (cyc 2) = ((3 : ℕ) : ℝ) ^ 2 * (1 - (numDerangements 3 : ℝ) / Nat.factorial 3) := by
  rw [meanR_eq, sum3.1]; norm_num [numDerangements, Nat.factorial]

end Superposition
