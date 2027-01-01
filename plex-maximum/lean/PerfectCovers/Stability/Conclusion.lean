module

public import PerfectCovers.Stability.Commutation
public import PerfectCovers.Stability.Close
public import PerfectCovers.Stability.Phases
public import PerfectCovers.Stability.Many
public import PerfectCovers.Groups.Direct
public import PerfectCovers.Full.Formula
public import PerfectCovers.Directions.Conclusion

@[expose] public section

/-! Uniform stability in both directions at the full reference count. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Stability

theorem reconstruct (h : Inverse ManyPeaks) : Inverse Close :=
  pass_inverse h
    (fun _ hn _ hL _ hk hs => phases_of_peaks hn hL hk hs)
    (fun _ hn _ hL _ _ _ => rows_of_phases hn hL)
    (fun _ hn _ _ _ _ hs => close_of_rows hn hs)

theorem forward (h : Inverse Close) : ForwardStability := by
  intro δ hd
  obtain ⟨r,hr,M,hM,hA⟩ := nearby_isotope_admissible
  obtain ⟨k,hk,hb,hs,N,hN,hc⟩ := h (min δ r / 30720) (by positivity)
  have he : 30720*k ≤ min δ r := by linarith
  refine ⟨k/100,by positivity,by linarith,max M N,hM.trans (le_max_left _ _),?_⟩
  intro m hm L hL hv
  obtain ⟨A,ha,hk'⟩ := hc m ((le_max_right _ _).trans hm) L hL hv
  have hh : (editDistance L A:ℝ) ≤ min δ r * m :=
    hk'.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
  refine ⟨A,hA m ((le_max_left _ _).trans hm) L A hL ha ?_ ?_,?_⟩
  · have hn := hM.trans ((le_max_left _ _).trans hm)
    have ht := Groups.top_pos hn
    linarith only [hv,mul_le_mul_of_nonneg_right hs ht.le,ht]
  · exact hh.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  · exact hh.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))

end Stability

/-- Uniform stability at the reference value. -/
theorem forward_stability : ForwardStability :=
  Stability.forward (Stability.reconstruct (Stability.many full_formula fine_separation))

/-- The tolerances are chosen before the order and square in both directions. -/
theorem stable_tables : StableTables := ⟨forward_stability,reverse_stability_direct⟩

end

end PerfectCovers
