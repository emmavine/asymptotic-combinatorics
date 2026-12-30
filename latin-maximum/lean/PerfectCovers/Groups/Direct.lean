module

public import PerfectCovers.Groups.Completion
public import PerfectCovers.Groups.Rate
public import PerfectCovers.Groups.Orders
public import PerfectCovers.Groups.Stability
public import PerfectCovers.Groups.Cost
public import NearTransversals.LatinEstimates

@[expose] public section

/-! Unconditional statements from the exact completion identity in admissible tables. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped Classical

noncomputable section

open Filter Topology

theorem admissible_rate : Groups.AdmissibleEstimate :=
  Groups.of_near near_estimate Groups.exact_deletion Groups.transfer_near

theorem admissible_sharp_direct : AdmissibleSharp := Groups.sharp_of_rate admissible_rate

theorem latin_sharp_direct : LatinSharp :=
  Groups.sharp_orders Groups.latin_law Groups.available admissible_sharp_direct

theorem reverse_stability_direct : ReverseStability :=
  Groups.reverse_of_sharp admissible_sharp_direct edit_bound

theorem edit_cost_direct : EditCost :=
  Groups.relative_cost admissible_sharp_direct Groups.absolute_cost

theorem strict_loss_direct : StrictLoss :=
  Groups.strict_of_cost admissible_sharp_direct edit_cost_direct

theorem tendsto_ratio_of_close_direct
    {ι : Type*} {f : Filter ι} {m : ι → ℕ} (hm : Tendsto m f atTop)
    (L A : ∀ i, Square (m i))
    (hL : ∀ᶠ i in f, IsLatin (L i)) (hA : ∀ᶠ i in f, Admissible (A i))
    (he : Tendsto (fun i => (editDistance (L i) (A i):ℝ) / m i) f (𝓝 0)) :
    Tendsto (fun i => (count (L i) (m i):ℝ) / latinTop (m i)) f (𝓝 1) :=
  Groups.tendsto_of_close reverse_stability_direct hm L A hL hA he

end

end PerfectCovers
