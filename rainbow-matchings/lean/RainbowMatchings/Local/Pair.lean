module

public import RainbowMatchings.Local.Contract

@[expose] public section

/-! A second-order approximation for two vertices and one colour. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {a d c : Fin n} {j : ℕ}

lemma second_aux (w : Work s χ j) (had : a ≠ d) (hc : c ≠ s) :
    |2 * Y s χ (j+1) c {a,d} -
      (∑ u, ∑ v, t s χ u v c * singleHit s χ c a d u v) * back (b s χ) 1 j -
      2 * t s χ a d c * doubleHit s χ j c a d -
      (∑ u, ∑ v, t s χ u v c * fourTerm s χ c a d u v) * back (b s χ) 2 j| ≤
      120540000000 * R n j 3 := by
  have he := bound_hits (fun u v => t s χ u v c)
    (fun u v => hitError s χ j c a d u v - fourTerm s χ c a d u v * back (b s χ) 2 j)
    {a,d} (fun u => mass_y w.four w.fac u c) (fun v => mass_x w.four w.fac v c)
    (j := j) (r := 2) (show (0:ℝ) ≤ 60250000000 by norm_num)
    (show (0:ℝ) ≤ 5000000 by norm_num)
    (fun u v ht => miss_bound w had c (t_ne ht).1)
    (fun u v ht => hit_bound w had hc (t_ne ht).1)
  simp only [hitError,mul_sub,sum_sub_distrib] at he
  rw [← Y_rec w.four w.fac, inside_sum,two_inside w.fac had] at he
  have hs : ({a,d} : VSet n).card = 2 := by simp [had]
  rw [hs] at he
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceMul] at he
  simp only [← mul_assoc, ← sum_mul] at he
  exact he.trans_eq (by ring)

/-- The coefficient of the parallel part before contraction against the outer row. -/
def P (n : ℕ) : ℝ := 4 * V n + 3 * C n - 1 / (2 * (n:ℝ))

def approx (s : Fin n) (χ : Coloring n) (j : ℕ) (c a d : Fin n) : ℝ :=
  t s χ a d c * back (b s χ) 1 j -
    4 * t s χ a d c ^ 2 * back (b s χ) 2 j +
    (P n * t s χ a d c - D s χ c a d) * back (b s χ) 3 j

lemma pair_second (w : Work s χ j) (had : a ≠ d) (hc : c ≠ s) :
    |Y s χ j c {a,d} - approx s χ j c a d| ≤ 1000000000000 * R n j 3 := by
  cases j with
  | zero =>
    simp only [Y_zero,approx,back_zero,mul_zero,sub_zero,add_zero,abs_zero]
    exact mul_nonneg (by norm_num) (R_nonneg _ _ _)
  | succ j =>
    have he := second_aux w.prev had hc
    have hs := mul_R (single_sum w.four w.fac had c) (w.prev.back 1)
    have hf := mul_R (four_sum w.four w.fac hc a d) (w.prev.back 2)
    rw [show 0+3 = 3 by rfl] at hs hf
    rw [R_step n j 3] at he hs hf
    rw [approx, back_one, back_succ (b s χ) 1, back_succ (b s χ) 2, P]
    rw [doubleHit] at he
    rw [abs_le] at he hs hf ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at he hs hf ⊢
    constructor <;> linarith [R_nonneg n (j+1) 3]

end

end RainbowMatchings.Local
