module

public import PerfectCovers.Half.Law

@[expose] public section

/-! Selecting the two defect rates before fixing the cardinality bound. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Rigidity

namespace Half

variable {n : ℕ} {L : Square n} {u : Point n}
  {G : Type} [AddCommGroup G] [Fintype G]

theorem transfer (hl : LocalLaw) (hr : DefectRigidity) : Transfer := by
  intro d hd hs C hC
  obtain ⟨ρ,hp,hR⟩ := hr d hd
  obtain ⟨r,hq,hV⟩ := hl C hC d hd
  let t := min ρ r
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨J,hJ⟩ := exists_nat_ge (3*C/t)
  let B := max C J
  have hc : C ≤ B := le_max_left _ _
  obtain ⟨D,hD,M,hM,g⟩ := hR B
  obtain ⟨N,hN,h⟩ := hV B
  refine ⟨D,hD,max M N,by omega,?_⟩
  intro m hm S H hH hF a p hS hdata
  let E := large S a t
  have hE : E.card ≤ B := by
    have hh := (few_large (n := m) (by omega) ht hdata.bad).trans hJ
    exact (show E.card ≤ J by exact_mod_cast hh).trans (le_max_right _ _)
  have he (w) (hw : w ∉ E) : ((badStar S a w).card:ℝ) ≤ t*m := low_star hw
  have hp' := mul_le_mul_of_nonneg_right (min_le_left ρ r) (Nat.cast_nonneg (α:=ℝ) m)
  have hq' := mul_le_mul_of_nonneg_right (min_le_right ρ r) (Nat.cast_nonneg (α:=ℝ) m)
  have ht' := h _ (by omega : N ≤ m) S H a E hS hE hdata.bad (fun w hw => (he w hw).trans hq')
  exact g m (by omega) S H a E hS (hdata.size.trans (Nat.add_le_add le_rfl hc))
    (fun i => (hdata.support i).trans (Nat.add_le_add le_rfl hc)) hE
    (hdata.bad.trans (Nat.mul_le_mul_right _ hc)) (fun w hw => (he w hw).trans hp')
    (large_law hd hs hdata (fun ψ => ht' ψ _ (hdata.peaks ψ) (hdata.close ψ)))

end Half

end

end PerfectCovers
