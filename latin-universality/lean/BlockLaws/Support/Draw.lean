module

public import BlockLaws.Support.Statement

/-!
# Decomposing table events into point masses
-/

@[expose] public section

namespace BlockLaws.Support
open Finset
noncomputable section

variable {n D i j k : ℕ}

/-- The decomposition is a finite sum identity. It does not need any
positivity assumption on the targets or feasibility of the margins. -/
theorem draw_finset (A : Array3 n D) (s : Sizes i) (t : Sizes j) (u : Sizes k)
    (T : Finset (Block D i j k → ℤ)) :
    draw n s t u (fun X Y Z => free A X Y Z ∈ T) = ∑ x ∈ T, point A s t u x := by
  classical
  simp only [point, draw, mass, avg, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun Z _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  by_cases ht : free A X Y Z ∈ T
  · rw [if_pos ht, Finset.sum_eq_single_of_mem _ ht]
    · rw [if_pos rfl]
    · intro a _ ha
      exact if_neg (Ne.symm ha)
  · rw [if_neg ht, Finset.sum_eq_zero]
    intro a ha
    apply if_neg
    intro he
    exact ht (he.symm ▸ ha)

end
end BlockLaws.Support
