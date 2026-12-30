module

public import NearTransversals.ProjectedRead
public import NearTransversals.MixedProfiles
public import NearTransversals.SelectDegree
public import NearTransversals.MarkExtraction

@[expose] public section

/-! Exact contraction and truncation of a profile of rows. -/

namespace NearTransversals

open Contour Finset Prox
open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {u : Point n}

def remainder (u z : Point n) : Point n :=
  fun p => (Real.sqrt n:ℂ) * perp u z p.1 p.2

def rowPlaces (K : I → Kind) := occurrences (fun j => (K j).places)

def rowDegree (K : I → Kind) (i : Fin 3) := (rowPlaces K i).card

def wordForm (u : Point n) (K : I → Kind) (v : I → Box n) (z : Point n) :=
  ∏ i : Fin 3, (∏ j ∈ rowPlaces K i, remainder u z (i,v j i)) *
    overlap u z i ^ (n-rowDegree K i)

def rowForm (w : Array3 n) (u : Point n) (lam : ℝ) (K : I → Kind) (z : Point n) :=
  ∑ v : I → Box n, (∏ j, Kind.weight w (scaled u) lam (K j) (v j)) * wordForm u K v z

theorem remainder_poly (u : Point n) (p : Coord n) : Contour.Poly (fun z => remainder u z p) :=
  (Contour.Poly.const _).mul (perp_poly _ _ _)

theorem wordForm_poly (u : Point n) (K : I → Kind) (v : I → Box n) :
    Contour.Poly (wordForm u K v) := by
  unfold wordForm
  apply Contour.Poly.prod
  intro i _
  apply Contour.Poly.mul _ ((overlap_poly _ _).pow _)
  apply Contour.Poly.prod
  exact fun _ _ => remainder_poly _ _

theorem rowForm_poly (w : Array3 n) (u : Point n) (lam : ℝ) (K : I → Kind) :
    Contour.Poly (rowForm w u lam K) := by
  unfold rowForm
  apply Contour.Poly.sum
  exact fun _ _ => (Contour.Poly.const _).mul (wordForm_poly _ _ _)

theorem wordForm_degree (hu : UnitBlocks u) (K : I → Kind) (v : I → Box n) :
    HasDegree u (rowDegree K) (wordForm u K v) := by
  intro c z
  rw [wordForm,wordForm,character3,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [hu.turn_overlap,← mul_assoc]
  congr 1
  rw [rowDegree,← prod_const,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by
    simp only [remainder,hu.turn_perp,Pi.smul_apply,smul_eq_mul]
    ring

theorem rowForm_degree (hu : UnitBlocks u) (w : Array3 n) (lam : ℝ) (K : I → Kind) :
    HasDegree u (rowDegree K) (rowForm w u lam K) := by
  intro c z
  rw [rowForm,rowForm,mul_sum]
  exact sum_congr rfl fun v _ => by rw [wordForm_degree hu K v c z,mul_left_comm]

theorem wordForm_read (hn : 0 < n) (u : Point n) (K : I → Kind) (v : I → Box n)
    (hp : Pass n K) :
    pairing (wordForm u K v) test = rowWord (scaled u) K v := by
  let F (i : Fin 3) := projectedWord (block (scaled u) i) (rowPlaces K i) (fun j => v j i)
  have he : wordForm u K v = fun z => ∏ i, F i (block z i) := by
    funext z
    simp only [wordForm,F,projectedWord,cross_scaled hn,axial_scaled hn,remainder,rowDegree]
  rw [he,pairing_blocks]
  exact prod_congr rfl fun i _ => read_projected _ _ _ (hp i)

theorem rowForm_read (hn : 0 < n) (w : Array3 n) (u : Point n) (lam : ℝ) (K : I → Kind)
    (hp : Pass n K) :
    pairing (rowForm w u lam K) test = rowMean w (scaled u) lam K := by
  unfold rowForm
  rw [pairing_sum _ (wordForm u K) _ (fun v _ => wordForm_poly _ _ _) test_poly]
  exact sum_congr rfl fun v _ => by rw [wordForm_read hn _ _ _ hp]

theorem rowForm_sector (hn : 0 < n) (w : Array3 n) (hu : UnitBlocks u) (lam : ℝ) (K : I → Kind)
    (α : ℝ) (hm : ⌊α*n⌋₊ ≤ n) :
    pairing (rowForm w u lam K) (sector α u) =
      if Pass ⌊α*n⌋₊ K then rowMean w (scaled u) lam K else 0 := by
  rw [pairing_degree α hu (rowForm_poly _ _ _ _) (rowForm_degree hu _ _ _)]
  by_cases hh : Pass ⌊α*n⌋₊ K
  · rw [if_pos hh, if_pos (show withinCut ⌊α*n⌋₊ (rowDegree K) from hh)]
    exact rowForm_read hn _ _ _ _ fun i => (hh i).trans hm
  · rw [if_neg hh,if_neg (show ¬ withinCut ⌊α*n⌋₊ (rowDegree K) from hh)]

end

end NearTransversals
