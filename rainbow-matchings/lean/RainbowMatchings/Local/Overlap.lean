module

public import RainbowMatchings.Local.Leading

@[expose] public section

/-! Overlap of distinct centred rows and elementary contraction bounds. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {j : ℕ}

lemma mul_R {k r : ℕ} {x y A B : ℝ} (hx : |x| ≤ A / (n:ℝ)^k)
    (hy : |y| ≤ B * R n j r) : |x * y| ≤ (A * B) * R n j (r+k) := by
  rw [abs_mul]
  refine (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq ?_
  unfold R
  rw [pow_add]
  ring

lemma t_R (w : Work s χ j) (x y c : Fin n) {z A : ℝ} {r : ℕ}
    (hz : |z| ≤ A * R n j r) : |t s χ x y c * z| ≤ A * R n j (r+1) := by
  rw [abs_mul]
  refine (mul_le_mul (t_abs w.four w.fac x y c) hz (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [← R_div]
  ring

lemma small_entry (hn : 4 ≤ n) (h : Factorization s χ) {x y c : Fin n}
    (hc : χ x y ≠ c) : |t s χ x y c| ≤ 2 / (n:ℝ)^2 := by
  have ht := n_pos hn
  have hp := pred_pos hn
  rw [t_eq h]
  refine (kernel_small hn hc).trans ?_
  field_simp
  linarith [n_four hn]

lemma same_col (h : Factorization s χ) {a d : Fin n} (had : a ≠ d) (y : Fin n) :
    χ a y ≠ χ d y := by
  rw [h.symm a y,h.symm d y]
  exact fun he => had ((h.row y).injective he)

lemma overlap (hn : 4 ≤ n) (h : Factorization s χ) {a d : Fin n} (had : a ≠ d)
    (c : Fin n) : ∑ y, |t s χ a y c| * |t s χ d y c| ≤ 8 / (n:ℝ)^3 := by
  have ht := n_pos hn
  calc
    _ ≤ ∑ y, (2/(n:ℝ)^2) * (|t s χ a y c| + |t s χ d y c|) := by
      refine sum_le_sum fun y _ => ?_
      by_cases he : χ a y = c
      · have hd : χ d y ≠ c := fun hc => same_col h had y (he.trans hc.symm)
        rw [mul_comm |t s χ a y c|]
        exact mul_le_mul (small_entry hn h hd) (le_add_of_nonneg_right (abs_nonneg _))
          (abs_nonneg _) (by positivity)
      · exact mul_le_mul (small_entry hn h he) (le_add_of_nonneg_left (abs_nonneg _))
          (abs_nonneg _) (by positivity)
    _ ≤ 2/(n:ℝ)^2 * (2/n + 2/n) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (mass_y hn h a c) (mass_y hn h d c))
        (by positivity)
    _ = _ := by ring

lemma overlap_total (hn : 4 ≤ n) (h : Factorization s χ) {a d : Fin n} (had : a ≠ d) :
    ∑ y, ∑ c, |t s χ a y c| * |t s χ d y c| ≤ 8 / (n:ℝ)^2 := by
  have ht := n_pos hn
  rw [sum_comm]
  calc
    _ ≤ ∑ _c : Fin n, 8/(n:ℝ)^3 := sum_le_sum fun c _ => overlap hn h had c
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      field_simp

lemma overlap_bound (hn : 4 ≤ n) (h : Factorization s χ) {a d : Fin n} (had : a ≠ d)
    (c : Fin n) :
    |∑ y, t s χ a y c * t s χ d y c| ≤ 8 / (n:ℝ)^3 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  exact overlap hn h had c

lemma overlap_total_bound (hn : 4 ≤ n) (h : Factorization s χ) {a d : Fin n} (had : a ≠ d) :
    |∑ y, ∑ c, t s χ a y c * t s χ d y c| ≤ 8 / (n:ℝ)^2 := by
  refine (abs_pair_sum _).trans ?_
  simp only [abs_mul]
  exact overlap_total hn h had

lemma overlap_triple (hn : 4 ≤ n) (h : Factorization s χ) {a d : Fin n} (had : a ≠ d)
    (u v : Fin n) :
    |∑ y, ∑ c, t s χ a y c * (t s χ d y c * t s χ u v c)| ≤ 8 / (n:ℝ)^3 := by
  refine (abs_pair_sum _).trans ?_
  simp only [abs_mul, ← mul_assoc]
  calc
    _ ≤ (∑ y, ∑ c, |t s χ a y c| * |t s χ d y c|) * (1/(n:ℝ)) := by
      simp only [sum_mul]
      exact sum_le_sum fun y _ => sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (t_abs hn h u v c) (by positivity)
    _ ≤ 8 / (n:ℝ)^2 * (1/n) := mul_le_mul_of_nonneg_right (overlap_total hn h had)
      (by positivity)
    _ = _ := by ring

lemma triple_bound (hn : 4 ≤ n) (h : Factorization s χ) (a d c : Fin n) :
    |∑ u, ∑ v, t s χ u v c * (t s χ a u c * t s χ d v c)| ≤ 4 / (n:ℝ)^3 := by
  refine (abs_pair_sum _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ (1/(n:ℝ)) * ((∑ u, |t s χ a u c|) * ∑ v, |t s χ d v c|) := by
      rw [sum_mul]
      simp only [mul_sum]
      exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (t_abs hn h u v c) (by positivity)
    _ ≤ (1/(n:ℝ)) * (2/n * (2/n)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mass_y hn h a c) (mass_y hn h d c) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ring

end

end RainbowMatchings.Local
