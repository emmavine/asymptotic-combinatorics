module

public import NearTransversals.PhaseDegree

@[expose] public section

/-! Pairing an eigenpolynomial with a sector selects precisely its three degrees. -/

namespace NearTransversals

open MeasureTheory Contour Prox Finset
open scoped ComplexConjugate Classical

noncomputable section

variable {n : ℕ} {u : Point n} {G : Point n → ℂ}

abbrev Choices (n : ℕ) := Fin 3 → Finset (Fin n)

def piece (u : Point n) (S : Choices n) (z : Point n) :=
  ∏ i : Fin 3, selection (perp u z i) (parallelPart u z i) (S i)

def withinCut (m : ℕ) (d : Fin 3 → ℕ) : Prop := ∀ i, d i ≤ m

theorem piece_degree (hu : UnitBlocks u) (S : Choices n) :
    HasDegree u (fun i => (S i).card) (piece u S) := by
  intro c z
  rw [piece,character3,piece,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [hu.turn_perp,hu.turn_parallel]
  simpa only [one_smul,one_pow,mul_one] using
    selection_scale (perp u z i) (parallelPart u z i) (S i) (c i) 1

theorem perp_poly (u : Point n) (i : Fin 3) (x : Fin n) : Contour.Poly (fun z => perp u z i x) :=
  (Contour.Poly.coord _).sub (parallelPart_poly _ _ _)

theorem piece_poly (u : Point n) (S : Choices n) : Contour.Poly (piece u S) := by
  unfold piece selection
  apply Contour.Poly.prod
  intro i _
  apply Contour.Poly.prod
  intro x _
  apply Contour.Poly.mul (Contour.Poly.const _)
  by_cases hx : x ∈ S i
  · simp only [if_pos hx]; exact perp_poly _ _ _
  · simp only [if_neg hx]; exact parallelPart_poly _ _ _

theorem test_pieces (u : Point n) : test = fun z => ∑ S, piece u S z := by
  funext z
  have he (i : Fin 3) : blockTest (block z i) =
      ∑ S, selection (perp u z i) (parallelPart u z i) S := by
    simpa only [perp_add,powerset_univ] using selection_sum (perp u z i) (parallelPart u z i)
  change (∏ i, blockTest (block z i)) = _
  simp only [he,Fintype.prod_sum,piece]

theorem sector_pieces (α : ℝ) (u : Point n) :
    sector α u = fun z =>
      ∑ S : Choices n with withinCut ⌊α*n⌋₊ (fun i => (S i).card), piece u S z := by
  funext z
  change (∏ i, low (perp u z i) (parallelPart u z i) ⌊α*n⌋₊) = _
  simp only [low,powerset_univ,sum_filter,Fintype.prod_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hh : withinCut ⌊α*n⌋₊ (fun i => (S i).card)
  · rw [if_pos hh]
    exact prod_congr rfl fun i _ => if_pos (hh i)
  · rw [if_neg hh]
    unfold withinCut at hh
    obtain ⟨i,hi⟩ := not_forall.mp hh
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem pairing_sum_right {ι : Type*} (s : Finset ι) (P : ι → Point n → ℂ)
    (hg : Contour.Poly G) (hp : ∀ i ∈ s, Contour.Poly (P i)) :
    pairing G (fun z => ∑ i ∈ s, P i z) = ∑ i ∈ s, pairing G (P i) := by
  let d := (Real.pi : ℂ)^Fintype.card (Coord n) * (n.factorial:ℂ)^3
  have he : original G (fun z => ∑ i ∈ s, P i z) = fun z => ∑ i ∈ s, original G (P i) z := by
    funext z
    simp only [original,map_sum,mul_sum,sum_mul]
  change (∫ z, original G (fun z => ∑ i ∈ s, P i z) z) / d =
    ∑ i ∈ s, (∫ z, original G (P i) z) / d
  rw [he, integral_finsetSum s (f := fun i => original G (P i))
    (fun i hi => original_integrable hg (hp i hi)), sum_div]

theorem pairing_degree (α : ℝ) (hu : UnitBlocks u) (hg : Contour.Poly G)
    {d : Fin 3 → ℕ} (hd : HasDegree u d G) :
    pairing G (sector α u) =
      if withinCut ⌊α*n⌋₊ d then pairing G test else 0 := by
  have hi (p : Prop) [Decidable p] (f : Choices n → ℂ) :
      (if p then ∑ x, f x else 0) = ∑ x, if p then f x else 0 := by by_cases h : p <;> simp [h]
  rw [sector_pieces,test_pieces u,pairing_sum_right _ _ hg (fun i _ => piece_poly _ _),
    pairing_sum_right _ _ hg (fun i _ => piece_poly _ _),sum_filter,hi]
  refine sum_congr rfl fun S _ => ?_
  by_cases hh : d = fun i => (S i).card
  · rw [hh]
  · rw [phase_orthogonal hu hg (piece_poly _ _) hd (piece_degree hu S) hh]
    simp

end

end NearTransversals
