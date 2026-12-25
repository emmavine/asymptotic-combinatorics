module

public import LargeDegrees.Box.Assembly
public import LargeDegrees.Box.PropB
public import LargeDegrees.Conditional

@[expose] public section

/-!
# Theorem A of the article, without any hypothesis
-/

namespace LargeDegrees

/-- The number of `d`-factors of an `s`-regular graph of small spectral norm, `d` and `s - d` at least `N / ω(N)`. -/
theorem importedFactorCount : ImportedFactorCount := Box.imported_of_propB Box.propB

/-- **Theorem A.** -/
theorem theoremA : TheoremA := theoremA_of_imported importedFactorCount

end LargeDegrees
