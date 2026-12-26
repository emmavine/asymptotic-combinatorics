module

public import SpectreKN.Statement
public import DiscrepancyKN.Main

/-!
# What the trilinear bound implies

`sections_of_trilinear`: the corollary on unions of rounds. `discrepancy_of_trilinear`: the discrepancy theorem.
-/

@[expose] public section


namespace SpectreKN

open Filter Finset Sequential DiscrepancyKN
open scoped Topology Classical

variable {N : ℕ}

theorem norm2_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ norm2 x := Real.sqrt_nonneg _

theorem norm2_sq {m : ℕ} (x : Fin m → ℝ) : norm2 x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- The indicator of a set. -/
def ind {m : ℕ} (X : Finset (Fin m)) (i : Fin m) : ℝ := if i ∈ X then 1 else 0

theorem norm2_ind {m : ℕ} (X : Finset (Fin m)) : norm2 (ind X) = Real.sqrt X.card := by
  unfold norm2 ind
  congr 1
  simp [ite_pow]

theorem sum_ind {m : ℕ} (X : Finset (Fin m)) : ∑ i, ind X i = X.card := by simp [ind]

theorem sum_ind_mul {m : ℕ} (X : Finset (Fin m)) (f : Fin m → ℝ) : ∑ i, ind X i * f i = ∑ i ∈ X, f i := by
  unfold ind
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

theorem prob_mono {P Q : (Fin (N - 1) → Equiv.Perm (Fin N)) → Prop} (h : ∀ F, P F → Q F) : prob N P ≤ prob N Q := by
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.2 (card_le_card fun F hF => ?_)
  obtain ⟨a, b⟩ := mem_filter.1 hF
  exact mem_filter.2 ⟨a, h F b⟩

theorem prob_le_one (P : (Fin (N - 1) → Equiv.Perm (Fin N)) → Prop) : prob N P ≤ 1 := by
  unfold prob
  exact div_le_one_of_le₀ (Nat.cast_le.2 (card_filter_le _ _)) (Nat.cast_nonneg _)

theorem tendsto_of_imp {P Q : ∀ n : ℕ, (Fin (2 * n - 1) → Equiv.Perm (Fin (2 * n))) → Prop} (h : ∀ n F, P n F → Q n F)
    (t : Tendsto (fun n => prob (2 * n) (P n)) atTop (𝓝 1)) :
    Tendsto (fun n => prob (2 * n) (Q n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds (fun n => prob_mono (h n)) fun n => prob_le_one _

theorem sections_of_trilinear (h : TheoremTrilinear) : TheoremSections := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, tendsto_of_imp (fun n F H X y hy => ?_) hC⟩
  set v := section_ F X y with hv
  have t := H (ind X) v y
  have e : tri F (ind X) v y = norm2 v ^ 2 := by
    unfold tri
    rw [hy, mul_zero, zero_div, sub_zero, norm2_sq]
    have a : ∀ i, ∑ u, ind X i * v u * y (F i u) = ind X i * ∑ u, v u * y (F i u) := by
      intro i
      rw [mul_sum]
      exact sum_congr rfl fun u _ => mul_assoc _ _ _
    rw [sum_congr rfl fun i _ => a i, sum_ind_mul, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum, sq]; rfl
  rw [e, norm2_ind, abs_of_nonneg (sq_nonneg _)] at t
  have v0 := norm2_nonneg v
  have p : 0 ≤ Real.sqrt X.card * norm2 y := mul_nonneg (Real.sqrt_nonneg _) (norm2_nonneg _)
  rcases v0.eq_or_lt with z | pos
  · rw [← z, mul_assoc]
    exact mul_nonneg (le_max_right _ _) p
  · have le : norm2 v * norm2 v ≤ max C 0 * Real.sqrt X.card * norm2 y * norm2 v := by
      refine le_trans (le_of_eq (sq _).symm) (t.trans ?_)
      refine le_trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) v0) (norm2_nonneg _))) (le_of_eq (by ring))
    exact le_of_mul_le_mul_right le pos

theorem tri_ind (F : Fin (N - 1) → Equiv.Perm (Fin N)) (X : Finset (Fin (N - 1))) (Y Z : Finset (Fin N)) :
    tri F (ind X) (ind Y) (ind Z) = (numPairs F X Y Z : ℝ) - (X.card : ℝ) * Y.card * Z.card / N := by
  unfold tri
  rw [sum_ind, sum_ind, sum_ind]
  congr 1
  have e : (numPairs F X Y Z : ℝ) = ∑ i ∈ X, ∑ v ∈ Y, ind Z (F i v) := by
    unfold numPairs ind
    rw [card_filter, sum_product]; push_cast; rfl
  have a : ∀ i, ∑ v, ind X i * ind Y v * ind Z (F i v) = ind X i * ∑ v ∈ Y, ind Z (F i v) := by
    intro i
    rw [← sum_ind_mul Y, mul_sum]
    exact sum_congr rfl fun u _ => mul_assoc _ _ _
  rw [e, sum_congr rfl fun i _ => a i, sum_ind_mul]

/-- The trilinear bound contains the discrepancy theorem. -/
theorem discrepancy_of_trilinear (h : TheoremTrilinear) : DiscrepancyKN.TheoremDiscrepancy := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), tendsto_of_imp (fun n F H X Y Z => ?_) hC⟩
  have t := H (ind X) (ind Y) (ind Z)
  rw [tri_ind, norm2_ind, norm2_ind, norm2_ind, ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_mul (by positivity)] at t
  exact t.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

end SpectreKN
