module

public import RainbowMatchings.Local.Two

@[expose] public section

/-! The leading terms on one marked letter. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {j : ℕ}

lemma Z_pair (w : Work s χ j) {a d : Fin n} (had : a ≠ d) (c : Fin n) :
    |Z s χ j c {a,d} + t s χ a d c * back (b s χ) 1 j| ≤ 202000 * R n j 2 := by
  have hx := X_pair w had
  have hy := Y_pair w had c
  rw [Z, abs_le]
  rw [abs_le] at hx hy
  constructor <;> linarith

lemma Y_none (w : Work s χ j) {c : Fin n} (hc : c ≠ s) :
    |Y s χ j c ∅ + C n * back (b s χ) 2 j| ≤ 3300000 * R n j 2 := by
  cases j with
  | zero =>
    simp only [Y_zero, back_zero, mul_zero, add_zero, abs_zero]
    exact mul_nonneg (by norm_num) (R_nonneg _ _ _)
  | succ j =>
    have he := weighted_pair (fun u v => t s χ u v c)
      (fun u v => Z s χ j c {u,v} + t s χ u v c * back (b s χ) 1 j)
      (mul_nonneg (show (0:ℝ) ≤ 202000 by norm_num) (R_nonneg n j 2))
      (mass_xy w.four w.fac c) (fun u v ht => Z_pair w.prev (t_ne ht).1 c)
    simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sq, ← sum_mul] at he
    rw [← Y_empty w.four w.fac, sq_colour w.four w.fac hc, R_step n j 2] at he
    rw [back_succ (b s χ) 1]
    rw [abs_le] at he ⊢
    constructor <;> linarith [R_nonneg n (j+1) 2]

lemma X_single_raw (w : Work s χ j) (x : Fin n) :
    X s χ (j+1) {x} =
      ∑ y, ∑ c, t s χ x y c * (Y s χ j c {y} - Y s χ j c {x,y}) := by
  rw [← insert_empty_eq, X_rec w.four w.fac j x ∅ (notMem_empty x)]
  refine sum_congr rfl fun y _ => sum_congr rfl fun c _ => ?_
  by_cases hxy : x = y
  · simp [hxy]
  rw [L_out (by simp [Ne.symm hxy] : y ∉ insert x ∅), L_out (notMem_empty y),
      neg_sub_neg, insert_comm y x, insert_empty_eq]

lemma X_single (w : Work s χ j) (x : Fin n) :
    |X s χ j {x} + V n * back (b s χ) 2 j| ≤ 80000 * R n j 2 := by
  cases j with
  | zero =>
    simp only [X_zero, singleton_ne_empty, if_false, back_zero, mul_zero, add_zero, abs_zero]
    exact mul_nonneg (by norm_num) (R_nonneg _ _ _)
  | succ j =>
    have he := weighted_pair (t s χ x)
      (fun y c => (Y s χ j c {y} - Y s χ j c {x,y}) +
        t s χ x y c * back (b s χ) 1 j)
      (mul_nonneg (show (0:ℝ) ≤ 2300 by norm_num) (R_nonneg n j 2))
      (mass_yc w.four w.fac x) (by
        intro y c ht
        have h₁ := Y_single w.prev y c
        have h₂ := Y_pair w.prev (t_ne ht).1 c
        rw [abs_le] at h₁ h₂ ⊢
        constructor <;> linarith)
    simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sq, ← sum_mul] at he
    rw [← X_single_raw w.prev, sq_vertex w.four w.fac, R_step n j 2] at he
    rw [back_succ (b s χ) 1]
    exact he.trans (by linarith [R_nonneg n (j+1) 2])

lemma Z_none (w : Work s χ j) {c : Fin n} (hc : c ≠ s) :
    |Z s χ j c ∅ - (b s χ j + C n * back (b s χ) 2 j)| ≤ 3300000 * R n j 2 := by
  rw [Z,X_empty]
  have he := Y_none w hc
  rw [abs_le] at he ⊢
  constructor <;> linarith

lemma Z_single (w : Work s χ j) (x c : Fin n) :
    |Z s χ j c {x} + V n * back (b s χ) 2 j| ≤ 80300 * R n j 2 := by
  rw [Z]
  have he := X_single w x
  have he' := Y_single w x c
  rw [abs_le] at he he' ⊢
  constructor <;> linarith

end

end RainbowMatchings.Local
