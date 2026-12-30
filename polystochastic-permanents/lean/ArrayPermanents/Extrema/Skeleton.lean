module

public import ArrayPermanents.Analytic

@[expose] public section

/-! Separate inputs for extremal classification and for comparison with the integral problem. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

def Attained (d : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ w : Weights d n, IsMaximizer w

def Lower (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∃ w : Weights d n, Polystochastic w ∧ target d n - ε ≤ value w

def Upper (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ w : Weights d n,
    Polystochastic w → value w ≤ target d n + ε

theorem maximum_of_bounds (ha : Attained d) (hl : Lower d) (hu : Upper d) :
    MaximumLimit d := by
  intro ε he
  obtain ⟨Nl,hlN,hl'⟩ := hl ε he
  obtain ⟨Nu,huN,hu'⟩ := hu ε he
  refine ⟨max Nl Nu, le_max_of_le_left hlN, ?_⟩
  intro n hn
  obtain ⟨w,hw⟩ := ha n (hlN.trans (le_of_max_le_left hn))
  obtain ⟨v,hv,hv'⟩ := hl' n (le_of_max_le_left hn)
  have ha' := hv'.trans (hw.2 v hv)
  have hb' := hu' n (le_of_max_le_right hn) w hw.1
  refine ⟨w,hw,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

structure Conclusions (d : ℕ) : Prop where
  half : HalfConstruction d
  maximum : MaximumLimit d
  exact : ExactReduction d

theorem assemble (ha : Attained d) (hs : StationaryFormula d) (ht : TwoCells d)
    (hc : StationaryFormula d → HalfConstruction d)
    (hl : StationaryFormula d → HalfConstruction d → Lower d)
    (hu : StationaryFormula d → Upper d)
    (hr : StationaryFormula d → TwoCells d → Lower d → ExactReduction d) :
    Conclusions d :=
  ⟨hc hs,maximum_of_bounds ha (hl hs (hc hs)) (hu hs),hr hs ht (hl hs (hc hs))⟩

theorem assemble_three (hs : StationaryFormula 3) (hm : MaximumLimit 3)
    (ht : StationaryFormula 3 → HalfStability)
    (hg : MaximumLimit 3 → IntegralityGap) : HalfStability ∧ IntegralityGap :=
  ⟨ht hs,hg hm⟩

end

end ArrayPermanents.Extrema
