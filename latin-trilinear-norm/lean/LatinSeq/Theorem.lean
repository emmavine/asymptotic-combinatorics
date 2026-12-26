module

public import LatinSeq.Main
public import LatinSeq.Counting.Few
public import LatinSeq.Sparse.Main
public import LatinSeq.Gauss.Main
public import LatinSeq.NormExp.Main
public import LatinSeq.NormColours.Main
public import LatinSeq.Moments.Bound
public import LatinSeq.Inclusion.Expansion
public import LatinSeq.Inclusion.NormRegular
public import LatinSeq.Variance.Count
public import LatinSeq.ZeroFree.Main
public import LatinSeq.Templates.Main
public import LatinSeq.Dense.Main
public import LatinSeq.Dense.Conc
public import LatinSeq.MeanUpper.Main
public import LatinSeq.Comparison.Main
public import LatinSeq.SmallBlock.Main
public import LatinSeq.TwoBlocks.Main
public import LatinSeq.Xw.Main
public import LatinSeq.Lower.Main

@[expose] public section

/-!
# The theorems, without hypothesis

The first rows of a uniformly random Latin square are close, in relative entropy and in total variation, to the rows
produced by the row by row random construction. The statements are in `Statement.lean`, which uses Mathlib only.

Origin. The statement in total variation is not new: Mira, *Counting and exact uniform generation of labeled Latin
squares*, preprint hexagon:2612.02237v1, Corollary 5.3, announces it, and for more rows (all but the last `h` rows,
`h → ∞`). We have not found there that the relative entropy tends to zero. Several steps of the proof are taken from
the same preprint; see `README.md`.
`numLatin_div_Pz` is in Section 5 of that preprint, which also evaluates the product.
-/

namespace LatinSeq

open Filter
open scoped Topology

/-- All the intermediate results. -/
theorem results : Results where
  avoid := Counting.avoid
  normExp := NormExp.normTailExp
  moments := Moments.stepMoments
  inclusion := Moments.stepInclusion
  normRegular := Moments.stepNormRegular
  normColours := NormColours.normTailColours
  countVariance := Moments.stepCountVariance
  zeroFree := ZeroFree.zeroFree
  templates := Tpl.templates
  taylorVariance := Moments.stepTaylorVariance
  dense := DenseCase.stepDense
  meanUpper := MeanUpper.stepMeanUpper
  concentration := DenseCase.stepConcentration
  sparse := Sparse.sparseUpper
  gauss := Gauss.gaussUpper
  gaussTail := Gauss.gaussTail
  smallBlock := SmallBlock.stepSmallBlock
  twoBlocks := TwoBlocks.stepTwoBlocks
  comparison := Compare.stepComparison
  xw := Xw.stepXw
  lower := Lower.stepLower

/-- For every `h ≥ blockSize n`, the relative entropy of all but the last `h` rows tends to zero, uniformly in `h`. -/
theorem theoremEntropy : TheoremEntropy := (theorems_of_results results).1

/-- For `κ < 1`, the relative entropy of the first `t ≤ κ n` rows tends to zero, uniformly in `t`. -/
theorem theoremEntropyLinear : TheoremEntropyLinear := (theorems_of_results results).2.1

/-- For every `h ≥ blockSize n`, the total variation distance for all but the last `h` rows tends to zero. -/
theorem theoremTV : TheoremTV := (theorems_of_results results).2.2.1

/-- For `κ < 1`, the total variation distance for the first `t ≤ κ n` rows tends to zero, uniformly in `t`. -/
theorem theoremTVLinear : TheoremTVLinear := (theorems_of_results results).2.2.2

/-- The number of Latin squares of order `n` is asymptotic to the product of the mean numbers `z_j` of perfect matchings
of uniform `j`-regular bipartite graphs. -/
theorem numLatin_div_Pz : Tendsto (fun n => (numLatin n : ℝ) / Pz n n) atTop (𝓝 1) := (tendsto_Kn_of results).2

end LatinSeq
