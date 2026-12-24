module

public import DenseHost.Steps
public import OneFactorizations.Final

@[expose] public section

/-!
# The facts on the complete graph which are used
-/

namespace DenseHost

open OneFactorizations

theorem known_smallBlock : SmallBlock := SmallBlocks.stepSmallBlock GaussEstimate.stepGauss

theorem known_denseExpansion : DenseExpansion :=
  MeanExpansion.stepDense' Inclusion.inclusionExpansion MeanBound.normTailRegular ClusterExpansion.stepZeroFree
    Variance.denseInput

theorem known_product : ProductAsymptotic :=
  RegularGraphs.productAsymptotic_of_dlt known_denseExpansion MiddleDegree.tendsto_dlt

theorem known_concentration : Concentration := MeanBound.concentration

end DenseHost
