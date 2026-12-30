module

public import PermutationDecompositions.Permutations.Conclusion
public import PermutationDecompositions.Swaps.Reduction
public import PermutationDecompositions.Cube.Conclusion
public import PermutationDecompositions.Local.Conclusion
public import PermutationDecompositions.Gap.Conclusion

@[expose] public section

/-! Hamilton decompositions and their number for permutation graphs. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

theorem reduction : Reduction := sufficient Cube.law Local.norm Gap.gap

/-- Symmetric or alternating groups in their natural permutation representation. -/
theorem small_supports : SmallSupports := Permutations.small reduction

/-- All two-letter exchanges, in both parities of the degree. -/
theorem complete_transpositions : CompleteTranspositions := Swaps.complete small_supports

/-- Consecutive exchanges, in both parities of the degree. -/
theorem bubble_sort : BubbleSort := Swaps.bubble small_supports

end

end PermutationDecompositions
