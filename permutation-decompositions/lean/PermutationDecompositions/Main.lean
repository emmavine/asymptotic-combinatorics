module

public import PermutationDecompositions.PermutationResult
public import PermutationDecompositions.Products.Conclusion
public import PermutationDecompositions.Petersen.Conclusion

@[expose] public section

/-! Exact Hamilton decompositions of permutation graphs and Cartesian products. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

/-- Connected regular factors of controlled order and maximum degree. -/
theorem many_factors : ManyFactors := Products.many reduction

/-- All sufficiently large Cartesian powers of the Petersen graph. -/
theorem petersen_powers : PetersenPowers := Petersen.power many_factors

end

end PermutationDecompositions
