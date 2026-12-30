module

public import NearTransversals.SingleAxes

@[expose] public section

/-! Radial normalization on the diagonal and homogeneity of the one-block test. -/

namespace NearTransversals.OneBlock

open Contour Prox Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ}

theorem scale_marked (w : Array3 n) (ζ c : ℂ) (z : Plane n) :
    markedPower w ζ (c • z) = c^3 * markedPower w ζ z := by
  rw [markedPower,markedPower,show repeatPoint (c • z) =
    rescale (fun _ => c) (repeatPoint z) by rfl,rescale_marked,prod_const,card_univ,Fintype.card_fin]

theorem scale_test (c : ℂ) (z : Plane n) :
    blockTest (c • z) = c^n * blockTest z := by
  rw [blockTest,blockTest,← show ∏ _ : Fin n, c = c^n by simp,← prod_mul_distrib]
  exact prod_congr rfl fun x _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring

theorem scale_projection (α : ℝ) (u : Point n) (c : ℂ) (z : Plane n) :
    projected α u (c • z) = c^n * projected α u z := by
  have he : repeatPoint (c • z) = rescale (fun _ => c) (repeatPoint z) := rfl
  have ha : parallelPart u (repeatPoint (c • z)) 0 = c • parallelPart u (repeatPoint z) 0 := by
    funext x
    simp only [he,parallelPart,rescale_overlap,Pi.smul_apply,smul_eq_mul]
    ring
  have hb : perp u (repeatPoint (c • z)) 0 = c • perp u (repeatPoint z) 0 := by
    rw [perp,perp,ha,smul_sub]
    rfl
  rw [projected,projected,ha,hb,low,low,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [selection_scale,← pow_add,Nat.add_sub_of_le (by simpa using S.card_le_univ)]

theorem scale_rest (α : ℝ) (A : Finset (Point n)) (c : ℂ) (z : Plane n) :
    rest α A (c • z) = c^n * rest α A z := by
  simp only [rest,scale_projection,scale_test,mul_sub,mul_sum]

theorem normalize_vector (hn : 0 < n) (y : Space (Fin n)) :
    ∃ z : Plane n, energy z = 1 ∧ readVec y = (‖y‖:ℂ) • z := by
  obtain ⟨u,hu,he⟩ := normalize_blocks hn (repeatPoint (readVec y))
  have hl : lengths (repeatPoint (readVec y)) 0 = ‖y‖ := rfl
  refine ⟨block u 0,hu 0,?_⟩
  have hh := congrArg (fun v => block v 0) he
  change readVec y = (lengths (repeatPoint (readVec y)) 0 : ℂ) • block u 0 at hh
  rwa [hl] at hh

theorem linear_bound (hn : 0 < n) (z : Plane n) : ‖linear z‖ ≤ ‖writeVec z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_write_sq]
  have hh := herm_bound (block (center n) 0) z
  rw [show energy (block (center n) 0) = 1 from unit_center hn 0,one_mul] at hh
  exact hh

end

end NearTransversals.OneBlock
