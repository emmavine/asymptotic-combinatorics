module

public import ArrayPermanents.Three.Results
public import ArrayPermanents.Assembly.Main
public import ArrayPermanents.Tails.Conclusion

@[expose] public section

/-! Uniform permanent formulas, maximum, stability and exact reduction. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

theorem stationary (hd : 3 ≤ d) : StationaryFormula d := by
  by_cases he : d = 3
  · subst d
    exact Cubic.stationary_three
  · have hh : 4 ≤ d := by omega
    exact (Assembly.results hh (Tails.off_center hh)).1

theorem two_cells (hd : 3 ≤ d) : TwoCells d :=
  Deletion.two_cells (by omega) (stationary hd)

theorem partial_higher (hd : 4 ≤ d) : PartialHigher d :=
  (Assembly.results hd (Tails.off_center hd)).2.1

theorem partial_correction (hd : 4 ≤ d) : PartialCorrection d :=
  (Assembly.results hd (Tails.off_center hd)).2.2

theorem near_diagonal (hd : 3 ≤ d) : NearDiagonal d := by
  by_cases he : d = 3
  · subst d
    exact near_diagonal_three
  · exact near_higher (by omega) (partial_higher (by omega))

theorem half_construction (hd : 3 ≤ d) : HalfConstruction d :=
  (Extrema.extremal hd (stationary hd) (two_cells hd)).1

theorem maximum_limit (hd : 3 ≤ d) : MaximumLimit d :=
  (Extrema.extremal hd (stationary hd) (two_cells hd)).2.1

theorem exact_reduction (hd : 3 ≤ d) : ExactReduction d :=
  (Extrema.extremal hd (stationary hd) (two_cells hd)).2.2

theorem integral_of_additive {w : Weights d n} (h : IsAdditive w) : Integral w := by
  obtain ⟨A,_,_,a,_,ha⟩ := h
  intro x
  rw [ha]
  split <;> simp

/-- At every sufficiently large nonexceptional order, the maximum over
zero-one arrays is attained and is the unrestricted maximum. -/
theorem integral_maximum (hd : 3 ≤ d) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ¬ exceptional d n →
      (∃ w : Weights d n, IsMaximizer w ∧ Integral w) ∧
        ∀ v : Weights d n, IsMaximizer v → IsAdditive v ∧ Integral v := by
  obtain ⟨M,hm,hM⟩ := maximum_limit hd 1 one_pos
  obtain ⟨N,_,hN⟩ := exact_reduction hd
  refine ⟨M+N,by omega,?_⟩
  intro n hn he
  obtain ⟨w,hw,_⟩ := hM n (by omega)
  have hc := hN n (by omega) he
  exact ⟨⟨w,hw,integral_of_additive (hc w hw)⟩,
    fun v hv => ⟨hc v hv,integral_of_additive (hc v hv)⟩⟩

end

end ArrayPermanents
