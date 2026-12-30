module

public import NearTransversals.Sectors
public import NearTransversals.Endpoint

@[expose] public section

/-! The contour identity for the actual polynomial tests in three parts. -/

namespace NearTransversals

open Contour Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ}

theorem overlap_poly (u : Point n) (i : Fin 3) : Contour.Poly (fun z => overlap u z i) :=
  Contour.Poly.sum _ (f := fun x z => conj (u (i,x)) * z (i,x))
    fun _ _ => (Contour.Poly.const _).mul (Contour.Poly.coord _)

theorem form_poly (w : Array3 n) : Contour.Poly (form w) := by
  unfold form
  apply Contour.Poly.div_const
  apply Contour.Poly.sum
  intro i _
  apply Contour.Poly.sum
  intro j _
  apply Contour.Poly.sum
  intro t _
  exact (((Contour.Poly.const _).mul (Contour.Poly.coord _)).mul (Contour.Poly.coord _)).mul (Contour.Poly.coord _)

theorem freeForm_poly : Contour.Poly (freeForm (n := n)) :=
  Contour.Poly.prod _ (f := fun i z => overlap (center n) z i)
    fun _ _ => overlap_poly _ _

theorem partialForm_poly (w : Array3 n) (k : ℕ) : Contour.Poly (partialForm w k) :=
  ((form_poly w).pow k).mul (freeForm_poly.pow _)

theorem test_poly : Contour.Poly (test (n := n)) := by
  unfold test
  apply Contour.Poly.prod
  intro i _
  apply Contour.Poly.prod
  intro j _
  exact (Contour.Poly.const _).mul (Contour.Poly.coord _)

theorem parallelPart_poly (u : Point n) (i : Fin 3) (x : Fin n) :
    Contour.Poly (fun z => parallelPart u z i x) :=
  (Contour.Poly.const _).mul (overlap_poly _ _)

theorem sector_poly (α : ℝ) (u : Point n) : Contour.Poly (sector α u) := by
  unfold sector
  apply Contour.Poly.prod
  intro i _
  apply Contour.Poly.sum
  intro S _
  apply Contour.Poly.prod
  intro x _
  apply Contour.Poly.mul (Contour.Poly.const _)
  by_cases hx : x ∈ S
  · simp only [if_pos hx]
    exact (Contour.Poly.coord _).sub (parallelPart_poly _ _ _)
  · simp only [if_neg hx]
    exact parallelPart_poly _ _ _

theorem residual_poly (α : ℝ) (A : Finset (Point n)) : Contour.Poly (residual α A) :=
  (test_poly.sub (sector_poly α (center n))).sub
    (Contour.Poly.sum A (f := fun u => sector α u) fun u _ => sector_poly α u)

/-- The marked polynomial is used to treat all numbers of free positions. -/
def marked (w : Array3 n) (ζ : ℂ) (z : Point n) : ℂ :=
  (form w z + ζ * freeForm z) / (1 + (‖ζ‖ : ℂ))

theorem marked_poly (w : Array3 n) (ζ : ℂ) : Contour.Poly (marked w ζ) :=
  ((form_poly w).add ((Contour.Poly.const ζ).mul freeForm_poly)).div_const _

/-- Apply the proved real-variable change of graph to the residual, without
an integrability or a change-of-contour hypothesis. -/
theorem marked_contour {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Array3 n) (ζ : ℂ) (α : ℝ) (A : Finset (Point n))
    {u : E → E} (hu : SmoothGrowth u) (L : Point n →L[ℝ] E) (R : E →L[ℝ] Point n)
    (hc : Coercive (fun z => R (u (L z)))) :
    pairing (fun z => marked w ζ z ^ n) (residual α A) =
      (∫ z, deformed (fun y => marked w ζ y ^ n) (residual α A)
        (fun y => R (u (L y))) z) /
        ((Real.pi : ℂ) ^ Fintype.card (Coord n) * (n.factorial : ℂ) ^ 3) := by
  unfold pairing
  exact congrArg (fun v => v / ((Real.pi : ℂ) ^ Fintype.card (Coord n) *
    (n.factorial : ℂ) ^ 3)) (deformation_of_growth ((marked_poly w ζ).pow n)
      (residual_poly α A) hu L R hc)

/-- The test is an exact sum of the residual and individually projected
sectors. No commutation of different projections is required. -/
theorem pairing_sectors (w : Array3 n) (k : ℕ) (α : ℝ) (A : Finset (Point n)) :
    pairing (partialForm w k) test = pairing (partialForm w k) (residual α A) +
      part w k α (center n) + ∑ u ∈ A, part w k α u := by
  let G := partialForm w k
  have hp : Contour.Poly G := partialForm_poly w k
  have hi (u : Point n) := original_integrable hp (sector_poly α u)
  have he : original G test = fun z =>
      original G (residual α A) z + original G (sector α (center n)) z +
      ∑ u ∈ A, original G (sector α u) z := by
    funext z
    simp only [original, residual, map_sub, map_sum, mul_sub, sub_mul, mul_sum, sum_mul]
    ring
  let d := (Real.pi : ℂ) ^ Fintype.card (Coord n) * (n.factorial : ℂ) ^ 3
  change (∫ z, original G test z) / d = (∫ z, original G (residual α A) z) / d +
    (∫ z, original G (sector α (center n)) z) / d + ∑ u ∈ A, (∫ z, original G (sector α u) z) / d
  have h₀ := original_integrable hp (residual_poly α A)
  have h₁ := hi (center n)
  have h₂ : Integrable (fun z => ∑ u ∈ A, original G (sector α u) z) :=
    integrable_finsetSum A (f := fun u => original G (sector α u)) (fun u _ => hi u)
  have ha : Integrable (fun z => original G (residual α A) z + original G (sector α (center n)) z) :=
    h₀.add h₁
  rw [he, integral_add ha h₂, integral_add h₀ h₁,
    integral_finsetSum A (f := fun u => original G (sector α u)) (fun u _ => hi u),
    add_div, add_div, sum_div]

/-- After linearity, only the square-free coefficient evaluation is needed. -/
def TestEvaluation (sizes : ℕ → ℕ → Prop) (p : Parameters) : Prop :=
  ∀ n ≥ p.start, ∀ w : Array3 n, Polystochastic w → ∀ k < n, sizes n k →
    (normalized w k : ℂ) = pairing (partialForm w k) test

theorem extraction_of_evaluation {sizes : ℕ → ℕ → Prop} {p : Parameters}
    (h : TestEvaluation sizes p) : Extraction sizes p := by
  intro n hn w hw k hk hs A _
  rw [h n hn w hw k hk hs, pairing_sectors w k p.α A]

end

end NearTransversals
