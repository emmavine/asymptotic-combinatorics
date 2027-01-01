module

public import BlockLaws.Exposure.Slices

@[expose] public section

namespace BlockLaws.Exposure
open Finset

noncomputable section

abbrev Kernel (n : ℕ) := Fin n → Fin n → ℝ

variable {n D i j : ℕ} {p : Colour i → ℝ} {q : Colour j → ℝ}
    {A : Array3 n D} {L H : ℝ}

/-- The linear form left after averaging over the first axis only. -/
def row (A : Array3 n D) (p : Colour i → ℝ) (X : Paint n i)
    (y z : Fin n) (d : Fin D) (a : Fin i) : ℝ :=
  ∑ x, (A x y z d : ℝ) * dev p (X x) a

def kernel (A : Array3 n D) (p : Colour i → ℝ) (u v : Pair D i j) (X : Paint n i) :
    Kernel n :=
  fun y t => ∑ z, row A p X y z u.1 u.2.1 * row A p X t z v.1 v.2.1

def meanKernel (A : Array3 n D) (p : Colour i → ℝ) (u v : Pair D i j) : Kernel n :=
  fun y t => avg (iid p) fun X => kernel A p u v X y t

def diagonal (q : Colour j → ℝ) (a b : Fin j) (M : Kernel n) : ℝ :=
  cov q a b * ∑ y, M y y

def quadratic (q : Colour j → ℝ) (a b : Fin j) (M : Kernel n) (Y : Paint n j) : ℝ :=
  ∑ y, ∑ t, M y t * dev q (Y y) a * dev q (Y t) b

theorem row_bound (hp : IsLaw p) (hA : Bounded A L) (X : Paint n i)
    (y z : Fin n) (d : Fin D) (a : Fin i) : |row A p X y z d a| ≤ L := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (hA.1 y z)
  apply sum_le_sum
  intro x _
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (dev_bound hp _ _)).trans (coord_le_weight _ _)

theorem row_change (hp : IsLaw p) (A : Array3 n D) (x : Fin n) (X T : Paint n i)
    (h : ∀ a, a ≠ x → X a = T a) (y z : Fin n) (d : Fin D) (a : Fin i) :
    |row A p X y z d a - row A p T y z d a| ≤ 2 * weight (A x y z) := by
  unfold row
  rw [← sum_sub_distrib,sum_eq_single x]
  · rw [← mul_sub,abs_mul,mul_comm 2]
    exact mul_le_mul (coord_le_weight _ _) (dev_change hp _ _ _) (abs_nonneg _) (weight_nonneg _)
  · intro t _ ht
    rw [h t ht,sub_self]
  · simp

theorem kernel_bound (hp : IsLaw p) (hA : Bounded A L) (X : Paint n i)
    (u v : Pair D i j) (y t : Fin n) : |kernel A p u v X y t| ≤ (n:ℝ) * L^2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, L^2 := by
      apply sum_le_sum
      intro z _
      rw [abs_mul,sq]
      have h := row_bound hp hA X y z u.1 u.2.1
      exact mul_le_mul h (row_bound hp hA X t z v.1 v.2.1) (abs_nonneg _)
        ((abs_nonneg _).trans h)
    _ = _ := by simp

theorem kernel_change (hp : IsLaw p) (hA : Bounded A L) (hL : 1 ≤ L)
    (u v : Pair D i j) (y t x : Fin n) (X T : Paint n i)
    (h : ∀ a, a ≠ x → X a = T a) :
    |kernel A p u v X y t - kernel A p u v T y t| ≤ 4 * L^2 := by
  have hL' : 0 ≤ L := by linarith
  unfold kernel
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ z, (2 * weight (A x y z) * L + L * (2 * weight (A x t z))) := by
      apply sum_le_sum
      intro z _
      rw [show ∀ a b c d : ℝ, a*b-c*d = (a-c)*b + c*(b-d) from
        fun a b c d => by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add
        (mul_le_mul (row_change hp A x X T h y z u.1 u.2.1)
          (row_bound hp hA X t z v.1 v.2.1) (abs_nonneg _)
          (mul_nonneg (by norm_num) (weight_nonneg _)))
        (mul_le_mul (row_bound hp hA T y z u.1 u.2.1)
          (row_change hp A x X T h t z v.1 v.2.1) (abs_nonneg _) hL')
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_right (hA.2.2 x y) hL',
        mul_le_mul_of_nonneg_left (hA.2.2 x t) hL']

theorem diagonal_change (hp : IsLaw p) (hq : IsLaw q) (hA : Bounded A L) (hL : 1 ≤ L)
    (u v : Pair D i j) (x : Fin n) (X T : Paint n i) (h : ∀ a, a ≠ x → X a = T a) :
    |diagonal q u.2.2 v.2.2 (kernel A p u v X) -
      diagonal q u.2.2 v.2.2 (kernel A p u v T)| ≤ 4 * (n:ℝ) * L^2 := by
  unfold diagonal
  rw [← mul_sub,abs_mul,← sum_sub_distrib]
  apply (mul_le_of_le_one_left (abs_nonneg _) (cov_bound hq _ _)).trans
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun y _ => kernel_change hp hA hL u v y y x X T h)).trans_eq ?_
  simp
  ring

theorem slice_rows (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (X : Paint n i) (Y : Paint n j) (z : Fin n) (u : Pair D i j) :
    slice A p q X Y z u = ∑ y, row A p X y z u.1 u.2.1 * dev q (Y y) u.2.2 := by
  unfold slice row
  rw [sum_comm]
  simp only [sum_mul]

theorem gram_expansion (A : Array3 n D) (p : Colour i → ℝ) (q : Colour j → ℝ)
    (X : Paint n i) (Y : Paint n j) (u v : Pair D i j) :
    (∑ z, slice A p q X Y z u * slice A p q X Y z v) =
      quadratic q u.2.2 v.2.2 (kernel A p u v X) Y := by
  simp only [slice_rows, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  unfold quadratic kernel
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  simp only [sum_mul]
  apply sum_congr rfl
  intro t _
  exact sum_congr rfl fun z _ => by ring

end
end BlockLaws.Exposure
