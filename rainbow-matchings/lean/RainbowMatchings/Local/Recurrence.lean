module

public import RainbowMatchings.Local.Marked

@[expose] public section

/-! The three exact recurrences for signed sums. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

lemma AA_expand (x y : Fin n) (f : VSet n → ℝ) (S : VSet n) :
    A x (A y f) S = L x (L y f) S + L y f S + A x f S := by
  simp only [A,L]
  ring

lemma Y_rec (hn : 4 ≤ n) (h : Factorization s χ) (j : ℕ) (c : Fin n) (S : VSet n) :
    2 * Y s χ (j+1) c S = ∑ u, ∑ v, t s χ u v c * L u (L v (Z s χ j c)) S := by
  rw [Y_raw h]
  simp only [AA_expand, mul_add, sum_add_distrib]
  have h₁ : ∑ u, ∑ v, t s χ u v c * L v (Z s χ j c) S = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, sum_x hn h, zero_mul, sum_const_zero]
  have h₂ : ∑ u, ∑ v, t s χ u v c * A u (Z s χ j c) S = 0 := by
    simp only [← sum_mul, sum_y hn h, zero_mul, sum_const_zero]
  rw [h₁,h₂,add_zero,add_zero]

lemma L_sub (x : Fin n) (f g : VSet n → ℝ) (S : VSet n) :
    L x (fun T => f T - g T) S = L x f S - L x g S := by
  simp only [L,A]
  ring

lemma X_rec (hn : 4 ≤ n) (h : Factorization s χ) (j : ℕ) (x : Fin n) (S : VSet n)
    (hx : x ∉ S) :
    X s χ (j+1) (insert x S) =
      ∑ y, ∑ c, t s χ x y c * (L y (Y s χ j c) (insert x S) - L y (Y s χ j c) S) := by
  rw [X_raw h]
  have expand (y c : Fin n) :
      A x (A y (Z s χ j c)) (insert x S) =
      L y (Y s χ j c) (insert x S) - L y (Y s χ j c) S +
      (A y (X s χ j) S - A y (X s χ j) (insert x S)) +
      (Y s χ j c (insert x S) - Y s χ j c S) := by
    rw [A, erase_insert hx, insert_idem]
    simp only [L,A,Z]
    ring
  simp only [expand, mul_add, sum_add_distrib]
  have h₁ : ∑ y, ∑ c, t s χ x y c *
      (A y (X s χ j) S - A y (X s χ j) (insert x S)) = 0 := by
    simp only [← sum_mul, sum_c hn h, zero_mul, sum_const_zero]
  have h₂ : ∑ y, ∑ c, t s χ x y c * (Y s χ j c (insert x S) - Y s χ j c S) = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, sum_y hn h, zero_mul, sum_const_zero]
  rw [h₁,h₂,add_zero,add_zero]

lemma Y_empty (hn : 4 ≤ n) (h : Factorization s χ) (j : ℕ) (c : Fin n) :
    2 * Y s χ (j+1) c ∅ = ∑ u, ∑ v, t s χ u v c * Z s χ j c {u,v} := by
  rw [Y_rec hn h]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases huv : u = v
  · simp [huv]
  rw [L_out (notMem_empty u), L_out (by simp [Ne.symm huv] : v ∉ insert u ∅),
    neg_neg, insert_comm v u, insert_empty_eq]

lemma b_rec (hn : 4 ≤ n) (h : Factorization s χ) (j : ℕ) :
    2 * (((j:ℝ)+1) * b s χ (j+1)) =
      -(∑ u, ∑ v, ∑ c, t s χ u v c * Y s χ j c {u,v}) := by
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← count_Y, mul_sum]
  simp_rw [Y_empty hn h]
  rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [Z, mul_sub, sum_sub_distrib, ← sum_mul, sum_c hn h, zero_mul, zero_sub]

end

end RainbowMatchings.Local
