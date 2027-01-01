module

public import ArrayPermanents.Extrema.Main
public import ArrayPermanents.Deletion.Bound
public import ArrayPermanents.Cubic.Local
public import ArrayPermanents.Consequences.Near
public import ArrayPermanents.Triples.Partial

@[expose] public section

/-! Unconditional results on the three-dimensional polytope. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

theorem maximum_three : MaximumLimit 3 :=
  Extrema.maximum_limit (by decide) Cubic.stationary_three

theorem half_three : HalfConstruction 3 :=
  Extrema.half_construction (by decide) Cubic.stationary_three

theorem exact_three : ExactReduction 3 :=
  Extrema.exact_reduction (by decide) Cubic.stationary_three
    (Deletion.two_cells (by decide) Cubic.stationary_three)

theorem stability_three : HalfStability :=
  (Extrema.three Cubic.stationary_three).1

theorem integrality_gap : IntegralityGap :=
  (Extrema.three Cubic.stationary_three).2

theorem near_diagonal_three : NearDiagonal 3 := near_three partial_three

/-- Every indicated half-valued array strictly beats every integral array.
The denominator in the ratio is an actual integral maximum. -/
theorem explicit_gap (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, n % 4 = 2 →
    (∃ (A : Type) (_ : AddCommGroup A) (a : Fin 3 → Fin n → A), DoubleFibres a) ∧
    ∃ v : Weights 3 n, Polystochastic v ∧ Integral v ∧
      (∀ u : Weights 3 n, Polystochastic u → Integral u → value u ≤ value v) ∧
      0 < value v ∧
      ∀ (A : Type) [AddCommGroup A] (a : Fin 3 → Fin n → A), DoubleFibres a →
        Polystochastic (half a) ∧ value v < value (half a) ∧
        |value (half a) / value v - Real.exp (1/4)| ≤ ε := by
  have hp : 0 < Real.exp (-(1:ℝ)/2)/2 := by positivity
  have hlt : Real.exp (-(1:ℝ)/2)/2 < Real.exp (-(1:ℝ)/4)/2 := by
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by norm_num)) (by norm_num)
  obtain ⟨δ,hd,hδ⟩ := Extrema.ratio_near hp hlt he
  obtain ⟨Nl,hl,hv⟩ := Extrema.integral_asymptotic δ hd
  obtain ⟨Nu,_,hw⟩ := half_three δ hd
  refine ⟨max Nl Nu,le_max_of_le_left hl,?_⟩
  intro n hn he'
  have hex : exceptional 3 n := ⟨by decide,he'⟩
  obtain ⟨hx,hh⟩ := hw n (le_of_max_le_right hn) hex
  obtain ⟨v,⟨hv,hi,hb⟩,hlv⟩ := hv n (le_of_max_le_left hn) he'
  have hr : Real.exp (-(1:ℝ)/4)/2 / (Real.exp (-(1:ℝ)/2)/2) = Real.exp (1/4) := by
    rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),← Real.exp_sub]
    congr 1
    norm_num
  have hc := (hδ _ _ (by simpa using hd.le : |Real.exp (-(1:ℝ)/4)/2 -
    Real.exp (-(1:ℝ)/4)/2| ≤ δ) hlv).1
  refine ⟨hx,v,hv,hi,hb,hc,?_⟩
  intro A _ a ha
  obtain ⟨hw,ha'⟩ := hh _ a ha
  rw [target,if_pos hex,if_pos rfl] at ha'
  rw [← hr]
  exact ⟨hw,(hδ _ _ ha' hlv).2⟩

end

end ArrayPermanents
