module

public import BlockLaws.Statement
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The finite support of integer block vectors
-/

@[expose] public section

namespace BlockLaws.Support
open Finset
noncomputable section

/-- All integer vectors with coordinate moduli bounded by a real number. -/
def box (α : Type) [Fintype α] [DecidableEq α] (M : ℝ) : Finset (α → ℤ) :=
  Fintype.piFinset (fun _ : α => Finset.Icc (-⌊M⌋) ⌊M⌋)

variable {n D i j k : ℕ}

/-- A uniform pointwise tail bound gives a bound for the full tail. -/
def TailBound (A : Array3 n D) (l : Mark D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (L R b : ℝ) : Prop :=
  (∀ x, R < radiusSq A l s t u x → point A s t u x ≤ b) →
    draw n s t u (fun X Y Z => R < radiusSq A l s t u (free A X Y Z)) ≤
      (2 * L * (n : ℝ) ^ 2 + 1) ^ Fintype.card (Block D i j k) * b

end
end BlockLaws.Support
