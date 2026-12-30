module

public import PerfectCovers.Stability.Conclusion

@[expose] public section

/-! A filter formulation of both directions of stability. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Filter Topology

namespace Maximum

/-- Total choice even at orders with no admissible square. -/
theorem closest_exists {n : ℕ} (L : Square n) :
    ∃ B : Square n, ∀ A : Square n, Admissible A →
      Admissible B ∧ editDistance L B ≤ editDistance L A := by
  let S := (univ : Finset (Square n)).filter Admissible
  by_cases h : S.Nonempty
  · obtain ⟨B,hB,hb⟩ := S.exists_min_image (editDistance L) h
    exact ⟨B,fun A hA => ⟨(mem_filter.mp hB).2,hb A (mem_filter.mpr ⟨mem_univ _,hA⟩)⟩⟩
  · exact ⟨L,fun A hA => False.elim (h ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩⟩)⟩

end Maximum

/-- This includes sequences with arbitrary repetitions and arbitrary initial orders. -/
theorem stability_iff {ι : Type*} {f : Filter ι} {m : ι → ℕ} (hm : Tendsto m f atTop)
    (L : ∀ i, Square (m i)) (hL : ∀ᶠ i in f, IsLatin (L i)) :
    Tendsto (fun i => (count (L i) (m i):ℝ) / latinTop (m i)) f (𝓝 1) ↔
      ∃ A : ∀ i, Square (m i), (∀ᶠ i in f, Admissible (A i)) ∧
        Tendsto (fun i => (editDistance (L i) (A i):ℝ) / m i) f (𝓝 0) := by
  constructor
  · intro h
    choose A hA using fun i => Maximum.closest_exists (L i)
    have he (δ : ℝ) (hd : 0 < δ) :
        ∀ᶠ i in f, Admissible (A i) ∧ (editDistance (L i) (A i):ℝ) / m i < δ := by
      obtain ⟨η,hη,_,N,hN,hc⟩ := forward_stability (δ/2) (by positivity)
      have hh := h.eventually (lt_mem_nhds (show 1-η < 1 by linarith))
      filter_upwards [hh,hm.eventually (eventually_ge_atTop N),hL] with i hi hn hT
      have hp : 0 < m i := hN.trans hn
      obtain ⟨B,hB,hD⟩ := hc (m i) hn (L i) hT
        ((lt_div_iff₀ (Groups.top_pos hp)).mp hi).le
      obtain ⟨ha,hb⟩ := hA i B hB
      exact ⟨ha,lt_of_le_of_lt ((div_le_iff₀ (by positivity)).mpr
        (le_trans (by exact_mod_cast hb) hD)) (by linarith)⟩
    refine ⟨A,(he 1 one_pos).mono fun _ hi => hi.1,Metric.tendsto_nhds.mpr ?_⟩
    intro δ hd
    filter_upwards [he δ hd] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    exact hi.2
  · rintro ⟨A,hA,h⟩
    exact tendsto_ratio_of_close_direct hm L A hL hA h

end

end PerfectCovers
