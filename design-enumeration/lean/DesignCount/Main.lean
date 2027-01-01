module

public import DesignCount.MainResult
public import DesignCount.CorrectionSize
public import DesignCount.Wick.Values

@[expose] public section

/-! # Main results

All the theorems are unconditional. Their statements are in `DesignCount.Statement`.
-/

namespace DesignCount

/-- **The number of simple designs** to any polynomial precision. -/
theorem main : MainTheorem := main_result

/-- **The size of the corrections.** -/
theorem correction_bound : CorrectionBound := correction_size

/-- **The logarithm of the number of simple designs**, with an explicit additive error. -/
theorem coarse_all : CoarseTheorem := coarse

/-- **Existence of simple designs** for every admissible index between `n^α` and `d - n^α`. -/
theorem existence_all : ExistenceTheorem := existence

/-- **The explicit formula for triple systems.** -/
theorem triple_all : TripleTheorem := triple_formula

end DesignCount
