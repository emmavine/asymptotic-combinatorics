module

public import PlexMaximum.Maximum.Limit
public import PlexMaximum.Recovery.Conclusion
public import PlexMaximum.Half.Transfer
public import PlexMaximum.Rigidity.Conclusion
public import PlexMaximum.Groups.Conclusion
public import PlexMaximum.Edits.Conclusion

@[expose] public section

/-! The maximum, its stability, exact extremizers, and the extension to groups. -/

namespace PlexMaximum

open NearTransversals Finset
open scoped Classical
open Filter Topology
open LatinPlexes (full)
open PerfectCovers (editDistance)

noncomputable section

variable {r : ℕ}

theorem group_estimate (hr : 1 ≤ r) : GroupEstimate r := Groups.group_estimate hr

theorem group_obstruction {n : ℕ} {G : Type} [Group G] [Fintype G]
    (e : G ≃ Fin n) (h : ¬ GroupCondition r G) : full (LatinPlexes.table e) r = 0 := by
  by_contra ht
  exact h (Groups.group_necessity e (Nat.pos_of_ne_zero ht))

theorem sharp (hr : 1 ≤ r) : Sharp r := Groups.sharp hr

theorem edit_bound (hr : 1 ≤ r) : EditBound r := Edits.edit_bound hr

theorem edit_cost (hr : 1 ≤ r) : EditCost r := Edits.edit_cost hr (sharp hr)

theorem strict_loss (hr : 1 ≤ r) : StrictLoss r := Edits.strict_loss hr (sharp hr)

theorem half_stability (hr : 1 ≤ r) : HalfStability r :=
  Half.stability hr (power_formula hr) (Rigidity.defect_rigidity hr)

theorem forward_stability (hr : 1 ≤ r) : Forward r :=
  Stability.forward hr (power_formula hr) (edit_bound hr) Edits.admissible_of_isotope_full

theorem reverse_stability (hr : 1 ≤ r) : Stability.Reverse r :=
  Stability.reverse_of_sharp hr (sharp hr) (edit_bound hr)

theorem stability_iff (hr : 1 ≤ r) {ι : Type*} {f : Filter ι} {m : ι → ℕ}
    (hm : Tendsto m f atTop) (L : ∀ i, Square (m i)) (hL : ∀ᶠ i in f, IsLatin (L i)) :
    Tendsto (fun i => (full (L i) r:ℝ) / top (m i) r) f (𝓝 1) ↔
      ∃ A : ∀ i, Square (m i), (∀ᶠ i in f, Admissible r (A i)) ∧
        Tendsto (fun i => (editDistance (L i) (A i):ℝ) / m i) f (𝓝 0) :=
  Stability.iff_close hr (forward_stability hr) (reverse_stability hr) hm L hL

theorem binary_approximation (hr : 1 ≤ r) : Binary.ApproximationAt r :=
  Binary.approximate hr (power_formula hr) PerfectCovers.fine_separation

theorem admissible_maximizers (hr : 1 ≤ r) : AdmissibleMaximizers r :=
  Maximum.exact_reduction (Maximum.example_of_sharp (sharp hr)) (forward_stability hr)
    (strict_loss hr)

theorem maximum_all_orders (hr : 1 ≤ r) : Maximum.AllOrders r :=
  Maximum.all_orders hr (power_formula hr) (sharp hr) (half_stability hr)

theorem maximum_limit (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ => (maximumCount n r:ℝ) / top n r -
      (if Odd r ∧ n % 4 = 2 then 1/2 else 1)) atTop (𝓝 0) :=
  Maximum.limit_of_bounds hr (maximum_all_orders hr)

end

end PlexMaximum
