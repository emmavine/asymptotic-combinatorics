module

public import PlexMaximum.Rare.Lift.Matching

@[expose] public section

/-! Regularity of weights induced by bounded cell weights of fixed row sum. -/

namespace PlexMaximum.Rare.Lift

open Finset LatinPlexes
open scoped Classical

noncomputable section

variable {n : ℕ} {L : Square n} {f : Cell n → ℝ} {p : Matching (2*n)}

/-- A weight on the base cells extends by zero off the copied support. -/
def placed (L : Square n) (f : Cell n → ℝ) : Weight (2*n) :=
  fun i j k => if base k = L (base i) (base j) then f (base i,base j) else 0

structure RowLaw (f : Cell n → ℝ) : Prop where
  positive : ∀ x, 0 < f x
  upper : ∀ x, f x ≤ 2
  total : ∀ x, ∑ y, f (x,y) = n

theorem two_copies (a : Fin n) (c : ℝ) :
    ∑ k : Fin (2*n), (if base k = a then c else 0) = 2*c := by
  rw [Tensor.sum_copies]
  simp [Fin.sum_univ_two,two_mul]

theorem column_total (L : Square n) (f : Cell n → ℝ) (i j : Fin (2*n)) :
    ∑ k, placed L f i j k = 2 * f (base i,base j) :=
  two_copies (L (base i) (base j)) (f (base i,base j))

theorem row_total (L : Square n) (hf : RowLaw f) (i : Fin (2*n)) :
    ∑ j, ∑ k, placed L f i j k = 2*((2*n:ℕ):ℝ) := by
  simp_rw [column_total]
  rw [Tensor.sum_copies]
  simp only [Fin.sum_univ_two,Tensor.base_copies,sum_add_distrib,← mul_sum,hf.total]
  push_cast
  ring

theorem placed_le (L : Square n) (hf : RowLaw f) (i j k : Fin (2*n)) :
    placed L f i j k ≤ 2 := by
  unfold placed
  split
  · exact hf.upper _
  · norm_num

theorem symbol_bound (hL : IsLatin L) (hf : RowLaw f) (i k : Fin (2*n)) :
    ∑ j, placed L f i j k ≤ 4 := by
  obtain ⟨y,hy⟩ := (hL.1 (base i)).surjective (base k)
  calc
    _ ≤ ∑ j : Fin (2*n), if base j = y then (2:ℝ) else 0 := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : base j = y
      · rw [if_pos hj]
        exact placed_le L hf _ _ _
      · have he : base k ≠ L (base i) (base j) :=
          fun e => hj ((hL.1 (base i)).injective (e.symm.trans hy.symm))
        simp [placed,he,hj]
    _ = _ := by rw [two_copies]; norm_num

/-- Only the two copies of the given row can contribute along a supported matching. -/
theorem collision_bound (hL : IsLatin L) (hf : RowLaw f) (hp : p ∈ choices L)
    (i : Fin (2*n)) : ∑ j, placed L f i (p.1 j) (p.2 j) ≤ 4 := by
  calc
    _ ≤ ∑ j : Fin (2*n), if base j = base i then (2:ℝ) else 0 := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : base j = base i
      · rw [if_pos hj]
        exact placed_le L hf _ _ _
      · have he : base (p.2 j) ≠ L (base i) (base (p.1 j)) :=
          fun e => hj ((hL.2 (base (p.1 j))).injective ((support hp j).trans e))
        simp [placed,he,hj]
    _ = _ := by rw [two_copies]; norm_num

theorem placed_at (f : Cell n → ℝ) (hp : p ∈ choices L) (i : Fin (2*n)) :
    placed L f i (p.1 i) (p.2 i) = f (base i,base (p.1 i)) :=
  if_pos (support hp i).symm

theorem regular (hL : IsLatin L) (hf : RowLaw f) : Regular (placed L f) (choices L) := by
  refine ⟨?_,fun i => (row_total L hf i).le,?_,symbol_bound hL hf,
    fun _ hp => collision_bound hL hf hp,?_⟩
  · intro i j k
    unfold placed
    split
    · exact (hf.positive _).le
    · exact le_rfl
  · intro i j
    rw [column_total]
    linarith only [hf.upper (base i,base j)]
  · intro p hp i
    rw [placed_at f hp]
    exact hf.positive _

theorem placed_product (f : Cell n → ℝ) (hp : p ∈ choices L) :
    productAt (placed L f) p = ∏ u ∈ projected p, f u := by
  rw [projected,prod_image (Fibres.mem_simple.mp (chosen_simple hp)).2,diagram,
    prod_image (entry_injective p).injOn]
  exact prod_congr rfl fun i _ => placed_at f hp i

end

end PlexMaximum.Rare.Lift

