module

public import OneFactorizations.RegularGraphs.Hypothesis
public import OneFactorizations.Entropy.Counting
public import OneFactorizations.RegularGraphs.Enumeration
public import OneFactorizations.Entropy.Gain
public import OneFactorizations.Entropy.Xw
public import OneFactorizations.GaussEstimate.Tail
public import OneFactorizations.ColourNorm.NormColours
public import OneFactorizations.SmallBlocks.TwoBlocks
public import OneFactorizations.ClusterExpansion.RookDisc
public import OneFactorizations.Inclusion.Expansion
public import OneFactorizations.Sequential.Final
public import OneFactorizations.Cumulants.Dense
public import OneFactorizations.Cumulants.Templates
public import OneFactorizations.Variance.Unconditional
public import OneFactorizations.MeanExpansion.Main

@[expose] public section

/-!
# Assembly of the main theorem

All the steps are put together; the enumeration of regular graphs, the norm tail and `Concentration` are arguments here.
-/

namespace OneFactorizations.RegularGraphs

open Finset Filter
open scoped Classical Topology

noncomputable section

/-- The main theorem from the enumeration of regular graphs, `NormTailRegular` and `Concentration`. -/
theorem main_of_normTail_concentration
    (lw : LiebenauWormald) (hNR : NormTailRegular) (hconc : Concentration) : MainTheorem := by
  have mw : McKayWormald := mcKayWormald_of_liebenauWormald lw
  have hinc : InclusionExpansion := Inclusion.inclusionExpansion
  have hzero : ZeroFree := ClusterExpansion.stepZeroFree
  have hsmall : SmallBlock := SmallBlocks.stepSmallBlock mw GaussEstimate.stepGauss
  have hgain : EntropyGain := Entropy.stepGain (SmallBlocks.stepTwoBlocks hsmall)
  have hcomp : Comparison :=
    Cumulants.stepComparison hinc hNR stepNormColours hzero
  have hlow : LowerBound := Sequential.stepLower hsmall hconc
  have hdense : DenseExpansion :=
    MeanExpansion.stepDense' hinc hNR hzero Variance.denseInput
  have hP : ProductAsymptotic := productAsymptotic_of_liebenauWormald lw hdense
  have hC := (col_equiv_product hlow hgain hcomp Entropy.stepXw).2
  rw [mainTheorem_iff_tendsto]
  have h := hC.mul hP
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 : Pz (2 * n) (dg n) ≠ 0 := (Pz_pos hn le_rfl).ne'
  have h2 := (mainTerm_pos hn).ne'
  field_simp

end

end OneFactorizations.RegularGraphs
