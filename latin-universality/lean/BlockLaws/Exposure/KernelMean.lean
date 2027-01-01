module

public import BlockLaws.Exposure.Rows

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

variable {n D i j : ℕ} {p : Colour i → ℝ} {q : Colour j → ℝ}
    {A : Array3 n D} {L H : ℝ}

theorem rotate_sum (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ y, ∑ z, ∑ x, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem mean_kernel_eval (hp : IsLaw p) (A : Array3 n D) (u v : Pair D i j) (y t : Fin n) :
    meanKernel A p u v y t =
      cov p u.2.1 v.2.1 * ∑ z, ∑ x, (A x y z u.1 : ℝ) * A x t z v.1 := by
  unfold meanKernel kernel row
  rw [avg_sum,mul_sum]
  exact sum_congr rfl fun z _ => avg_linear_pair hp _ _
    (fun x => (A x y z u.1 : ℝ)) (fun x => (A x t z v.1 : ℝ))

theorem conditional_mean (hq : IsLaw q) (a b : Fin j) (M : Kernel n) :
    avg (iid q) (quadratic q a b M) = diagonal q a b M := by
  unfold quadratic diagonal
  simp only [avg_sum,mul_assoc,mul_avg,avg_two_coords hq,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,if_true]
  rw [← sum_mul,mul_comm]

theorem gram_mean (hp : IsLaw p) (A : Array3 n D) (q : Colour j → ℝ) (u v : Pair D i j) :
    avg (iid p) (fun X => diagonal q u.2.2 v.2.2 (kernel A p u v X)) / (n:ℝ)^2 =
      pairCov A p q u v := by
  unfold diagonal
  rw [mul_avg,avg_sum]
  change cov q u.2.2 v.2.2 * (∑ y, meanKernel A p u v y y) / (n:ℝ)^2 = _
  simp only [mean_kernel_eval hp]
  rw [← mul_sum]
  unfold pairCov gram
  rw [rotate_sum (fun x y z => (A x y z u.1 : ℝ) * A x y z v.1)]
  ring

theorem mean_kernel_row (hp : IsLaw p) (hA : Bounded A L) (hL : 1 ≤ L)
    (u v : Pair D i j) (y : Fin n) : ∑ t, |meanKernel A p u v y t| ≤ (n:ℝ) * L^2 := by
  have hL' : 0 ≤ L := by linarith
  calc
    _ ≤ ∑ t, ∑ z, ∑ x, weight (A x y z) * weight (A x t z) := by
      apply sum_le_sum
      intro t _
      rw [mean_kernel_eval hp,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (cov_bound hp _ _)).trans
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro z _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul (coord_le_weight _ _) (coord_le_weight _ _)
        (abs_nonneg _) (weight_nonneg _)
    _ ≤ ∑ _ : Fin n, L^2 := by
      rw [rotate_sum]
      apply sum_le_sum
      intro z _
      calc
        _ ≤ ∑ x, weight (A x y z) * L := by
          apply sum_le_sum
          intro x _
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hA.2.1 x z) (weight_nonneg _)
        _ ≤ _ := by
          rw [← sum_mul,sq]
          exact mul_le_mul_of_nonneg_right (hA.1 y z) hL'
    _ = _ := by simp

theorem mean_kernel_col (hp : IsLaw p) (hA : Bounded A L) (hL : 1 ≤ L)
    (u v : Pair D i j) (t : Fin n) : ∑ y, |meanKernel A p u v y t| ≤ (n:ℝ) * L^2 := by
  apply le_trans _ (mean_kernel_row hp hA hL v u t)
  apply sum_le_sum
  intro y _
  have h : meanKernel A p u v y t = meanKernel A p v u t y := by
    unfold meanKernel
    congr 1
    funext X
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]

end
end BlockLaws.Exposure
