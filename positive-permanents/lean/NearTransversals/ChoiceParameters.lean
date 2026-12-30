module

public import NearTransversals.ConstantSector

@[expose] public section

/-! Numerical choices made before the order, the array and the matching size. -/

namespace NearTransversals

open Finset
open scoped BigOperators Classical

noncomputable section

open Reveal

structure AdmissibleParameters (s : Savings) (p : Parameters) : Prop where
  fits : s.Fits p.α p.ε
  main : constantCost s p.α ≤ p.C
  mixed : 2*s.cost ≤ p.C

theorem choose_parameters (s : Savings) : ∃ p : Parameters, AdmissibleParameters s p := by
  let α : ℝ := 1/(3*(48*s.M)^2)
  have hm := s.threshold
  have hh := s.mpos
  have ha : 0 < α := by unfold α; positivity
  have hb : α ≤ 1/100 := by
    unfold α
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hl : 3*α*(48*s.M)^2 ≤ 1 := by
    unfold α
    exact le_of_eq (by field_simp)
  have he : 2*(α/10^8)*(s.M:ℝ)^2 ≤ 1 := by
    linarith only [hl,mul_nonneg ha.le (sq_nonneg (s.M:ℝ))]
  let C := max (constantCost s α) (2*s.cost)
  have hc : 0 < C := (constantCost_pos s ha).trans_le (le_max_left _ _)
  let p : Parameters := ⟨α,α/10^8,C,1,ha,hb,by positivity,le_rfl,hc,le_rfl⟩
  exact ⟨p,⟨hl,he⟩,le_max_left _ _,le_max_right _ _⟩

theorem compatible_parameters : ∃ s : Savings, ∃ p : Parameters, AdmissibleParameters s p :=
  ⟨Savings.standard,choose_parameters Savings.standard⟩

end

end NearTransversals
