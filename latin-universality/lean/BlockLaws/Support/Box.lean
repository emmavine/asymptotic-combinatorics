module

public import BlockLaws.Support.Statement

/-!
# Counting integer vectors and bounding the coordinates of the table
-/

@[expose] public section

namespace BlockLaws.Support
open Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {M : ℝ}

theorem mem_box {x : α → ℤ} : x ∈ box α M ↔ ∀ a, |(x a : ℝ)| ≤ M := by
  rw [box, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, ← abs_le]
  simp only [Int.le_floor, Int.cast_abs]

theorem box_card (α : Type) [Fintype α] [DecidableEq α] (hm : 0 ≤ M) :
    ((box α M).card : ℝ) = (2 * (⌊M⌋ : ℝ) + 1) ^ Fintype.card α := by
  have hp := Int.floor_nonneg.mpr hm
  have he : ((Finset.Icc (-⌊M⌋) ⌊M⌋).card : ℝ) = 2 * (⌊M⌋ : ℝ) + 1 := by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Nat.cast_pow, he]

theorem box_card_le (α : Type) [Fintype α] [DecidableEq α] (hm : 0 ≤ M) :
    ((box α M).card : ℝ) ≤ (2 * M + 1) ^ Fintype.card α := by
  rw [box_card α hm]
  have hp : (0 : ℝ) ≤ ⌊M⌋ := by exact_mod_cast Int.floor_nonneg.mpr hm
  exact pow_le_pow_left₀ (by positivity) (by linarith [Int.floor_le M]) _

variable {n D i j k : ℕ} {A : Array3 n D} {L : ℝ}

/-- The sum defining any entry uses only a subset of the available marks. -/
theorem table_bound (ha : Bounded A L) (X : Paint n i) (Y : Paint n j) (Z : Paint n k)
    (a : Full D i j k) : |(table A X Y Z a : ℝ)| ≤ L * (n : ℝ) ^ 2 := by
  simp only [table, Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x : Fin n, ∑ _y : Fin n, L := by
      refine sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun y _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply le_trans _ (ha.2.2 x y)
      refine sum_le_sum fun z _ => ?_
      have hw : |(A x y z a.1 : ℝ)| ≤ weight (A x y z) :=
        single_le_sum (f := fun d => |(A x y z d : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ _)
      split
      · exact hw
      · simpa only [Int.cast_zero, abs_zero] using (abs_nonneg _).trans hw
    _ = _ := by simp; ring

/-- The box contains the free block vector for every coloring. -/
theorem free_mem_box (ha : Bounded A L) (X : Paint n i) (Y : Paint n j) (Z : Paint n k) :
    free A X Y Z ∈ box (Block D i j k) (L * (n : ℝ) ^ 2) :=
  mem_box.mpr fun a => table_bound ha X Y Z (inject a)

end
end BlockLaws.Support
