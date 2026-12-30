module

public import RainbowMatchings.Local.Pair

@[expose] public section

/-! Cubic moments and the dimension-dependent coefficients. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

def slope (n : ℕ) : ℝ := (1-2/((n:ℝ)-1))/n
def intercept (n : ℕ) : ℝ := (1-1/((n:ℝ)-1))/((n:ℝ)-1)/(n:ℝ)^2

lemma t_cube (s : Fin n) (χ : Coloring n) (a d c : Fin n) :
    t s χ a d c ^ 3 = slope n * t s χ a d c ^ 2 + intercept n * t s χ a d c := by
  unfold t slope intercept
  split_ifs <;> ring

lemma cube_total (hn : 4 ≤ n) (h : Factorization s χ) :
    ∑ a, ∑ d, ∑ c, t s χ a d c ^ 3 = slope n * (1-2/(n:ℝ)) := by
  simp only [t_cube,sum_add_distrib,← mul_sum,sum_c hn h,mul_zero,
    sum_const_zero,add_zero,sq_total hn h]

lemma cube_bound (hn : 4 ≤ n) :
    |slope n * (1-2/(n:ℝ)) - 1/n| ≤ 6/(n:ℝ)^2 := by
  have ht := n_pos hn
  have hp := pred_pos hn
  rw [slope,abs_le]
  constructor <;> field_simp <;> nlinarith [n_four hn]

lemma parallel_bound (hn : 4 ≤ n) :
    |P n * (1-2/(n:ℝ)) - 5/n| ≤ 30/(n:ℝ)^2 := by
  have ht := n_pos hn
  have hp := pred_pos hn
  rw [P,V,C,abs_le]
  constructor <;> field_simp <;> nlinarith [n_four hn,sq_nonneg ((n:ℝ)-4)]

def cross (s : Fin n) (χ : Coloring n) : ℝ :=
  ∑ a, ∑ d, ∑ c, t s χ a d c * D s χ c a d

lemma sum_approx (hn : 4 ≤ n) (h : Factorization s χ) (j : ℕ) :
    (∑ a, ∑ d, ∑ c, t s χ a d c * approx s χ j c a d) =
      (1-2/(n:ℝ)) * back (b s χ) 1 j -
      4 * (slope n * (1-2/(n:ℝ))) * back (b s χ) 2 j +
      (P n * (1-2/(n:ℝ)) - cross s χ) * back (b s χ) 3 j := by
  rw [← cube_total hn h, ← sq_total hn h,cross]
  simp only [mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  rw [approx]
  ring

lemma compare_sum (hn : 4 ≤ n) (h : Factorization s χ) (j : ℕ) :
    ((∑ a, ∑ d, ∑ c, t s χ a d c * approx s χ j c a d) +
        2 * (firstTerm (b s χ) j + nextTerm (gamma χ) (b s χ) j / n)) =
      -4 * ((slope n * (1-2/(n:ℝ)) - 1/n) * back (b s χ) 2 j) +
      (P n * (1-2/(n:ℝ)) - 5/n) * back (b s χ) 3 j -
      (cross s χ - 8 * gamma χ / n) * back (b s χ) 3 j := by
  rw [sum_approx hn h,firstTerm,nextTerm]
  ring

end

end RainbowMatchings.Local
