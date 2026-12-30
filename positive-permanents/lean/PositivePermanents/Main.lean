module

public import PositivePermanents.Principal
public import PositivePermanents.Applications.Threshold
public import PositivePermanents.Blocks.Obstruction
public import PositivePermanents.Below.Zero
public import PositivePermanents.Effect.Conclusion
public import PositivePermanents.Limits.Conclusion

@[expose] public section

/-! Full permanent estimates, obstructions and uniform noise thresholds. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents

variable {d n : ℕ}

theorem dense_counting (hd : 3 ≤ d) : DenseCounting d :=
  Applications.count (by omega) (diffuse hd)

theorem dyadic_counting (hd : 3 ≤ d) : Applications.DyadicCounting d :=
  Applications.above (by omega) (bounded hd)

theorem dyadic_example (_hd : 3 ≤ d) (ho : Odd d) : DyadicExample d :=
  Cyclic.dyadic ho

theorem centered_bound (hd : 3 ≤ d) (hn : 0 < n) (w : Weights d n) (hw : Polystochastic w) :
    CenteredBound w (Real.sqrt (second w - 1)) :=
  Below.centered (by omega) hn hw

theorem below_two (hd : 3 ≤ d) : BelowTwo d :=
  Below.estimate (by omega) (spectral hd)

theorem zero_condition (hd : 3 ≤ d) : Below.ZeroCondition d :=
  Below.zero (by omega) (spectral hd)

theorem mixture_identity (hd : 3 ≤ d) : Mixture.Exact d := Mixture.exact_mixture hd

theorem mixture_profiles (hd : 3 ≤ d) : Mixture.Profiles d := Mixture.profiles hd

theorem noise_thresholds (hd : 3 ≤ d) : Noise.Threshold d := Limits.thresholds hd

theorem noise_window (hd : 3 ≤ d) : Noise.Critical d := Limits.critical hd

theorem minimum_limit (hd : 3 ≤ d) : Noise.MinimumLimit d := Limits.minimum_limit hd

theorem minimum_error (hd : 3 ≤ d) (ho : Odd d) : Effect.FineMinimum d := Effect.fine hd ho

end

end PositivePermanents
