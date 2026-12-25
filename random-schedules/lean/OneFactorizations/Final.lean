module

public import OneFactorizations.RegularGraphs.Final
public import OneFactorizations.CentredMoments.Conc
public import OneFactorizations.MeanBound.NormTail
public import OneFactorizations.MeanBound.Main

@[expose] public section

/-!
# The asymptotic number of one-factorizations of the complete graph

The theorem has no hypothesis. The two cases of the enumeration of regular graphs which the proof needs are proved
here: the middle degree `n` on `2n` vertices (`MiddleDegree.tendsto_dlt`; known from McKay and Wormald, European J.
Combin. 11 (1990), and from Liebenau and Wormald, J. Eur. Math. Soc. 26 (2024)) and an upper bound for small degrees
(`SparseUpper.card_regs_le_sparse`; known from McKay and Wormald, Combinatorica 11 (1991)).
-/

namespace OneFactorizations

/-- The number of ordered one-factorizations of `K_{2n}` is asymptotic to
`2^(n-1) * exp (n/2 - 2/3) * (d!^2 / d^d)^n`, `d = 2n - 1`. -/
theorem oneFactorizations_asymptotic : MainTheorem :=
  RegularGraphs.main_of_normTail_concentration MeanBound.normTailRegular MeanBound.concentration

end OneFactorizations

