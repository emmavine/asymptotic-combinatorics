module

public import PositivePermanents.Limits.Lower
public import PositivePermanents.Rates.Conclusion

@[expose] public section

/-! Two noise thresholds and their transition laws. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Noise Effect Filter Real
open scoped Topology

namespace Limits

variable {d n : ℕ} {δ : ℕ → ℝ} {L ε : ℝ}

theorem thresholds (hd : 3 ≤ d) : Threshold d := by
  intro δ h
  exact ⟨(upper hd h).trans (Rates.threshold h),(lower hd h).trans (Rates.disappear h)⟩

theorem critical (hd : 3 ≤ d) : Critical d :=
  fun _ h _ hc => approximation hd h (Rates.critical h hc)

theorem minimum_limit (hd : 3 ≤ d) : MinimumLimit d :=
  fun _ h _ hc => minimum hd h (scale_zero hc) (Rates.low h hc)

end Limits

end

end PositivePermanents
