module

public import PerfectCovers.Labels.Translation

@[expose] public section

/-! One common offset removes all but a linear number of defects. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Labelling

variable {n : ℕ} {L : Square n} {A : Finset (Point n)} {M K d ε : ℝ}
  {H G : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]

theorem average_error (a : Coord n → G) (c : AddChar G ℂ → ℂ) (M : ℝ)
    (h : ∀ χ, ∑ p, ‖c χ * χ (defect L a p) - 1‖^2 ≤ 1000*M*n) :
    ∑ p, error c (defect L a p) ≤ (Fintype.card G:ℝ)*(1000*M*n) := by
  unfold error
  rw [sum_comm]
  exact (sum_le_sum (fun χ _ => h χ)).trans_eq (by simp [AddChar.card_eq])

theorem shift : Shift := by
  intro J hJ hF m hm S hS K hK a s h he
  choose c hc hE using fun χ => scalar_error hK hS a χ (h χ) (he χ)
  let : Nonempty (Cell m) := ⟨⟨⟨0,hm⟩,⟨0,hm⟩⟩⟩
  obtain ⟨r,_,hr⟩ := exists_min_image (univ : Finset (Cell m)) (fun p => error c (defect S a p))
    univ_nonempty
  let t := defect S a r
  refine ⟨translate a t,?_,fun χ => translate_rays a t χ (he χ)⟩
  have hu (p : Cell m) : defect S (translate a t) p ≠ 0 ↔ defect S a p ≠ t := by
    rw [translate_defect, ne_eq, ne_eq, sub_eq_zero]
  let q : ℝ := Fintype.card J
  have hq : 0 < 2*q := by unfold q; positivity
  apply le_of_mul_le_mul_left _ hq
  have hw : 2*q*((badCells S (translate a t)).card:ℝ) =
      ∑ p : Cell m, if defect S a p ≠ t then 2*q else 0 := by
    simp only [badCells, hu, ← sum_filter,sum_const,nsmul_eq_mul,mul_comm (2*q)]
  rw [hw]
  refine (sum_le_sum (fun p _ => control c hc (defect S a p) t (hr p (mem_univ p)))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (average_error a c K hE)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold q defectBudget
  ring

end Labelling

end

end PerfectCovers
