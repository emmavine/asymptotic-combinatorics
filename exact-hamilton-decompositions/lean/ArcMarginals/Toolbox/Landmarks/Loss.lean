module

public import ArcMarginals.Toolbox.Landmarks.SegmentDraw

@[expose] public section

/-!
# The mass lost by forbidding a small set of arrivals
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Toolbox.Landmarks

open Finset Toolbox Proofs ArcMarginals

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma iterP_add (P : ι → ι → ℝ) (i j : ℕ) (f : ι → ℝ) :
    iterP P (i + j) f = iterP P i (iterP P j f) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    funext u
    rw [Nat.add_right_comm]
    change ∑ v, P u v * iterP P (i + j) f v = _
    rw [ih]; rfl

/-- First passage through `F0`. -/
lemma loss_tele (P : ι → ι → ℝ) (P0 : ∀ x y, 0 ≤ P x y) (F0 : Finset ι) (f : ι → ℝ)
    (f0 : ∀ x, 0 ≤ f x) (t : ℕ) (u : ι) :
    iterP P t f u - iterP (restr P F0) t f u ≤
      ∑ j ∈ range t, iterP P (j + 1) (fun v => if v ∈ F0 then iterP P (t - (j + 1)) f v else 0) u := by
  induction t generalizing u with
  | zero => simp [iterP]
  | succ t ih =>
    have e : iterP P (t + 1) f u - iterP (restr P F0) (t + 1) f u =
        (∑ v, P u v * (if v ∈ F0 then iterP P t f v else 0)) +
          ∑ v, P u v * (if v ∈ F0 then 0 else iterP P t f v - iterP (restr P F0) t f v) := by
      change ∑ v, P u v * iterP P t f v - ∑ v, restr P F0 u v * iterP (restr P F0) t f v = _
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      unfold restr
      split_ifs <;> ring
    rw [e, sum_range_succ', add_comm]
    refine add_le_add ?_ (le_of_eq ?_)
    swap
    · change _ = ∑ v, P u v * (if v ∈ F0 then iterP P (t + 1 - (0 + 1)) f v else 0)
      simp
    have h1 : ∀ v, (if v ∈ F0 then 0 else iterP P t f v - iterP (restr P F0) t f v) ≤
        ∑ j ∈ range t, iterP P (j + 1)
          (fun w => if w ∈ F0 then iterP P (t - (j + 1)) f w else 0) v := by
      intro v
      split_ifs
      · refine sum_nonneg fun j _ => iterP_nn P0 (fun w => ?_) _ v
        split_ifs
        · exact iterP_nn P0 f0 _ w
        · exact le_rfl
      · exact ih v
    refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (P0 u v)).trans_eq ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [show t + 1 - (j + 1 + 1) = t - (j + 1) by omega]
    rfl

end

end Toolbox.Landmarks
