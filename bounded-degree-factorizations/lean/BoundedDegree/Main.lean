module

public import BoundedDegree.LargeColours.Main
public import BoundedDegree.Corollaries.Main
public import BoundedDegree.Local.Boundary.Final
public import BoundedDegree.Local.Core.Reduce
public import BoundedDegree.Local.Core.Values.VCore
public import BoundedDegree.Local.Core.Values.ICore
public import BoundedDegree.Local.Core.Zones.Main
public import BoundedDegree.Local.Core.Polymers.ZCore
public import BoundedDegree.Local.Core.Price.Plan
public import BoundedDegree.Local.Core.Price.Log.Main
public import BoundedDegree.Local.Core.Price.Coef.CoefCore
public import BoundedDegree.Local.Core.Price.Shift.Theorem

@[expose] public section

/-!
# The theorems
-/

namespace BoundedDegree

open BoundedDegree.Local BoundedDegree.Local.Core BoundedDegree.Local.Core.Price BoundedDegree.Local.Core.Shift

/-- The local estimate (Theorem 3.2 of the article). -/
theorem localEstimate : LocalEstimate :=
  Boundary.localEstimate_of_core fun L Δ h => by
    have h4 : 4 ≤ L := by
      by_contra hc
      have h3 : (L : ℝ) ≤ 3 := by exact_mod_cast (show L ≤ 3 by omega)
      unfold tau0 at h
      linarith
    exact boundaryCore_of L Δ h (Poly.zCore Δ)
      (pCore_of Δ (PLog.logCore Δ) (shiftCore_of Δ fun L => Coef.coefCore L Δ) fun L => Coef.coefCore L Δ)
      (vCore L Δ) (iCore L Δ h4) (KZones.kCore Δ)

/-- Special case of Theorem A (at most two large degrees). -/
theorem theoremB : TheoremB := theoremB_of_local localEstimate

/-- **Corollary B** of the article. -/
theorem theoremA : TheoremA := fun Δ ε hε => by
  obtain ⟨N₀, h⟩ := theoremB Δ ε hε
  exact ⟨N₀, fun N hN r d hd hΔ => h N hN r d hd ∅ (by simp) (by simp) (fun i _ => hΔ i)⟩

/-- Corollary C in the form of the first version. -/
theorem corollaryC : CorollaryC := (corollaries_of_local localEstimate).1

/-- The same, the hypothesis is sharp. -/
theorem corollaryCSharp : CorollaryCSharp := (corollaries_of_local localEstimate).2.1

/-- **Corollary D**, the mean number of factors. -/
theorem corollaryDMean : CorollaryDMean := (corollaries_of_local localEstimate).2.2.1

/-- **Corollary D**, the lists with three factors. -/
theorem corollaryDCount : CorollaryDCount := (corollaries_of_local localEstimate).2.2.2

end BoundedDegree
