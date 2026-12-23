module

public import OneFactorizations.RegularGraphs.Final
public import OneFactorizations.CentredMoments.Conc
public import OneFactorizations.MeanBound.NormTail
public import OneFactorizations.MeanBound.Main

@[expose] public section

/-!
# The asymptotic number of one-factorizations of the complete graph

The only hypothesis is the published asymptotic formula for the number of regular graphs
(`RegularGraphs.LiebenauWormald`: Liebenau and Wormald, J. Eur. Math. Soc. 26 (2024), Corollary 1.5).
-/

namespace OneFactorizations

/-- The number of ordered one-factorizations of `K_{2n}` is asymptotic to
`2^(n-1) * exp (n/2 - 2/3) * (d!^2 / d^d)^n`, `d = 2n - 1`. -/
theorem oneFactorizations_asymptotic (lw : RegularGraphs.LiebenauWormald) : MainTheorem :=
  RegularGraphs.main_of_normTail_concentration lw MeanBound.normTailRegular MeanBound.concentration

end OneFactorizations

