module

public import BlockLaws.Statement
public import BlockLaws.Model.Scale
public import BlockLaws.Model.Condition

@[expose] public section

namespace BlockLaws.Comparison
open Finset

/-- Conversion of the local theorem into uniform comparison on the full table.
    The hypothesis and conclusion use the same scale and the same validity test. -/
def Transfer : Prop := LocalLaw → UniversalLaw

/-- Fill in the omitted colour from the sum and the other colours. -/
def complete (s : ℤ) {i : ℕ} (f : Fin i → ℤ) : Colour i → ℤ
  | none => s - ∑ a, f a
  | some a => f a

/-- Complete the last colour, then the second and finally the first.
    This is the same map for all arrays with the given line sums. -/
def rebuild {D i j k : ℕ} (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) : Full D i j k → ℤ
  | (d,a,b,c) =>
    complete (l d * t b * u c) (fun r =>
      complete (l d * s (some r) * u c) (fun w =>
        complete (l d * s (some r) * t (some w)) (fun v =>
          x ((d,r,w),v)) c) b) a

example : complete 5 (fun _ : Fin 1 => 7) none = -2 := by simp [complete]

example {D i j k : ℕ} (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (x : Block D i j k → ℤ) (b : Block D i j k) : rebuild l s t u x (inject b) = x b :=
  rfl

end BlockLaws.Comparison
