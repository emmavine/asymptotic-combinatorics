module

public import BlockLaws.Enumeration.Skeleton
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Exact recovery of counts from uniform sampling -/

@[expose] public section

namespace BlockLaws.Enumeration

open Finset
noncomputable section

variable {i n : ℕ} {s : Sizes i}

theorem average_mul_card (hs : 0 < (assignments n s).card) (f : Paint n i → ℝ) :
    avg (uniform n s) f * (assignments n s).card = ∑ X ∈ assignments n s, f X := by
  have hp : (0 : ℝ) < (assignments n s).card := by exact_mod_cast hs
  rw [avg, sum_mul]
  conv_rhs => rw [assignments, sum_filter]
  refine sum_congr rfl fun X _ => ?_
  by_cases h : Fits s X
  · rw [uniform, if_pos h, if_pos h]
    field_simp
  · simp [uniform, h]

theorem mass_mul_card (hs : 0 < (assignments n s).card) (E : Paint n i → Prop)
    [DecidablePred E] : mass (uniform n s) E * (assignments n s).card =
      ∑ X ∈ assignments n s, if E X then (1 : ℝ) else 0 := by
  rw [← average_mul_card hs]
  congr 1
  unfold avg mass
  refine sum_congr rfl fun X _ => ?_
  by_cases h : E X <;> simp [h]

/-- Pull the three cardinalities through the three nested uniform averages. -/
theorem uniform_count : UniformCount := by
  classical
  intro n D i j k A s t u E hs ht hu
  rw [law, draw, ← mul_assoc, ← mul_assoc, average_mul_card hs, sum_mul, sum_mul]
  rw [triples, card_filter, sum_product, Nat.cast_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [average_mul_card ht, sum_mul, sum_product, Nat.cast_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [mass_mul_card hu, Nat.cast_sum]
  refine sum_congr rfl fun Z _ => ?_
  by_cases h : E (table A X Y Z) <;> simp [h]

end
end BlockLaws.Enumeration
