module

public import NearTransversals.SingleSectors
public import NearTransversals.SelectDegree

@[expose] public section

/-! Polynomial identities under restriction to the diagonal. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ}

theorem restrict_poly {G : Point n → ℂ} (h : Contour.Poly G) :
    Contour.Poly (fun z => G (repeatPoint z)) := by
  induction h with
  | const _ => exact Contour.Poly.const _
  | coord p => exact Contour.Poly.coord p.2
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g

theorem linear_poly : Contour.Poly (linear (n := n)) :=
  restrict_poly (overlap_poly (center n) 0)

theorem cubic_poly (w : Array3 n) : Contour.Poly (cubicForm w) :=
  restrict_poly (form_poly w)

theorem power_poly (w : Array3 n) (k : ℕ) : Contour.Poly (partialPower w k) :=
  ((cubic_poly w).pow k).mul (linear_poly.pow _)

theorem test_poly : Contour.Poly (blockTest (n := n)) := by
  unfold blockTest
  apply Contour.Poly.prod
  exact fun _ _ => (Contour.Poly.const _).mul (Contour.Poly.coord _)

def component (u : Point n) (S : Finset (Fin n)) (z : Plane n) :=
  selection (perp u (repeatPoint z) 0) (parallelPart u (repeatPoint z) 0) S

theorem component_poly (u : Point n) (S : Finset (Fin n)) : Contour.Poly (component u S) := by
  unfold component selection
  apply Contour.Poly.prod
  intro x _
  apply Contour.Poly.mul (Contour.Poly.const _)
  by_cases hx : x ∈ S
  · simp only [if_pos hx]
    exact restrict_poly (perp_poly u 0 x)
  · simp only [if_neg hx]
    exact restrict_poly (parallelPart_poly u 0 x)

theorem projected_poly (α : ℝ) (u : Point n) : Contour.Poly (projected α u) :=
  Contour.Poly.sum ((univ : Finset (Fin n)).powerset.filter (fun S : Finset (Fin n) => S.card ≤ ⌊α*n⌋₊))
    (f := component u) fun _ _ => component_poly _ _

theorem rest_poly (α : ℝ) (A : Finset (Point n)) : Contour.Poly (rest α A) :=
  (test_poly.sub (projected_poly α (center n))).sub
    (Contour.Poly.sum A (f := projected α) fun _ _ => projected_poly _ _)

theorem components (u : Point n) : blockTest = fun z => ∑ S, component u S z := by
  funext z
  have he := selection_sum (perp u (repeatPoint z) 0) (parallelPart u (repeatPoint z) 0)
  rw [perp_add,powerset_univ] at he
  exact he

theorem projected_components (α : ℝ) (u : Point n) :
    projected α u = fun z => ∑ S : Finset (Fin n) with S.card ≤ ⌊α*n⌋₊, component u S z := by
  funext z
  simp only [projected,low,powerset_univ,component]

end

end NearTransversals.OneBlock
