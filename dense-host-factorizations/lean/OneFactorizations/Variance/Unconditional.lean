module

public import OneFactorizations.Variance.Assembly
public import OneFactorizations.Cumulants.Templates
public import OneFactorizations.ClusterExpansion.RookDisc
public import OneFactorizations.Inclusion.Expansion

@[expose] public section

/-!
# The input at dense degrees
-/

namespace OneFactorizations.Variance

open OneFactorizations

theorem denseInput : DenseInput :=
  dense_main Inclusion.inclusionExpansion ClusterExpansion.stepZeroFree Cumulants.templates

end OneFactorizations.Variance

