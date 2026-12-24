module

public import MultiIndex.Tail
public import MultiIndex.Numeric

/-!
# The main theorem

For every fixed `k ≥ 3`, with probability tending to one,
`e^{k-2} + 1/4 ≤ n^{k-2} C ≤ e^{k-2} + 18`.
-/

@[expose] public section

namespace MultiIndex

theorem lowerBound : LowerBound := fun _ hk => lower_bound hk

/-- **Main theorem**, with the constant `18`. -/
theorem mainStatement18 : MainStatement18 :=
  statement_of_steps lowerBound fragStep exponentStep tailStep firstStage otherStages
    (fun _ _ h0 h1 h2 => gg_mono h0 h1 h2) numeric

/-- **Main theorem**, with an unspecified absolute constant. -/
theorem mainStatement : MainStatement := ⟨18, mainStatement18⟩

end MultiIndex
