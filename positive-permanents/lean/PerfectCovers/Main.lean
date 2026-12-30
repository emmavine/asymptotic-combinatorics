module

public import PerfectCovers.Half.Conclusion

@[expose] public section

/-! The maximum number of transversals in Latin squares. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Filter Topology

/-- The maximum is over all Latin squares, with their labels left in place. -/
def maximumCount (n : ℕ) : ℕ :=
  (univ.filter (fun L : Square n => IsLatin L)).sup (fun L => count L n)

/-- Both residue classes are covered by a single limit. -/
theorem maximum_limit :
    Tendsto (fun n : ℕ => (maximumCount n:ℝ) / latinTop n -
      (if n % 4 = 2 then 1/2 else 1)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨N,hN,h⟩ := maximum_all_orders (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  let c : ℝ := if n % 4 = 2 then 1/2 else 1
  obtain ⟨hu,L,hL,hl⟩ := h n hn
  let T := univ.filter (fun R : Square n => IsLatin R)
  have ht : L ∈ T := mem_filter.mpr ⟨mem_univ _,hL⟩
  have hm : count L n ≤ maximumCount n := le_sup (f := fun R : Square n => count R n) ht
  have ha : c-ε/2 ≤ (maximumCount n:ℝ)/latinTop n :=
    (le_div_iff₀ (Groups.top_pos (hN.trans hn))).mpr (hl.trans (Nat.cast_le.mpr hm))
  have hb : (maximumCount n:ℝ)/latinTop n ≤ c+ε/2 := by
    obtain ⟨R,hR,hr⟩ := T.exists_max_image (fun R => count R n) ⟨L,ht⟩
    have hh : maximumCount n ≤ count R n := Finset.sup_le hr
    exact (div_le_iff₀ (Groups.top_pos (hN.trans hn))).mpr
      ((Nat.cast_le.mpr hh).trans (hu R (mem_filter.mp hR).2))
  rw [Real.dist_eq,sub_zero]
  change |(maximumCount n:ℝ)/latinTop n - c| < ε
  rw [abs_lt]
  constructor <;> linarith

end

end PerfectCovers
