module

public import Spectre.Statement
public import Discrepancy.Main

/-!
# What the trilinear bound implies

`sections_of_trilinear`: corollary 2. `discrepancy_of_trilinear`: the conjecture of Linial and Luria (three indicators).
-/

@[expose] public section


namespace Spectre

open Filter Finset
open scoped Topology

variable {n : ℕ}

theorem norm2_nonneg (x : Fin n → ℝ) : 0 ≤ norm2 x := Real.sqrt_nonneg _

theorem norm2_sq (x : Fin n → ℝ) : norm2 x ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- The indicator of a set. -/
def ind (X : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ X then 1 else 0

theorem norm2_ind (X : Finset (Fin n)) : norm2 (ind X) = Real.sqrt X.card := by
  unfold norm2 ind
  congr 1
  simp [ite_pow]

theorem sum_ind (X : Finset (Fin n)) : ∑ i, ind X i = X.card := by simp [ind]

/-- A larger event has a larger probability; both tend to one. -/
theorem tendsto_of_imp {P Q : ∀ n : ℕ, (Fin n → Equiv.Perm (Fin n)) → Prop} (h : ∀ n F, P n F → Q n F)
    (t : Tendsto (fun n => Intercalates.prob n (P n)) atTop (𝓝 1)) :
    Tendsto (fun n => Intercalates.prob n (Q n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds
    (fun n => Discrepancy.prob_mono fun F _ => h n F) fun n => Discrepancy.prob_le_one _

theorem sections_of_trilinear (h : TheoremTrilinear) : TheoremSections := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, tendsto_of_imp (fun n F H X y hy => ?_) hC⟩
  set v := section_ F X y with hv
  have t := H (ind X) v y
  have e : tri F (ind X) v y = norm2 v ^ 2 := by
    unfold tri
    rw [hy, mul_zero, zero_div, sub_zero, norm2_sq, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    have : ∑ r, ind X r * v c * y (F r c) = v c * ∑ r ∈ X, y (F r c) := by
      rw [mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ X)]
      have z : ∑ r ∈ univ.filter (fun r => ¬r ∈ X), ind X r * v c * y (F r c) = 0 :=
        sum_eq_zero fun r hr => by unfold ind; rw [if_neg (mem_filter.1 hr).2]; ring
      rw [z, add_zero, filter_univ_mem]
      exact sum_congr rfl fun r hr => by unfold ind; rw [if_pos hr]; ring
    rw [this, sq]; rfl
  rw [e, norm2_ind, abs_of_nonneg (sq_nonneg _)] at t
  have v0 := norm2_nonneg v
  rcases v0.eq_or_lt with z | p
  · rw [← z] at t ⊢
    by_contra c
    rw [not_le] at c
    -- the constant may be negative only if the right-hand side vanishes with `v`
    have := H (ind X) (fun _ => 0) y
    have n0 : norm2 (fun _ : Fin n => (0 : ℝ)) = 0 := by simp [norm2]
    have s := norm2_nonneg y
    have q := Real.sqrt_nonneg (X.card : ℝ)
    have hp : 0 < Real.sqrt X.card * norm2 y := by
      rcases (mul_nonneg q s).eq_or_lt with k | k
      · rw [mul_assoc, ← k, mul_zero] at c; exact absurd c (lt_irrefl _)
      · exact k
    have big := H (ind X) (ind X) y
    have a := abs_nonneg (tri F (ind X) (ind X) y)
    have nx : 0 < norm2 (ind X) := by
      rw [norm2_ind]; exact pos_of_mul_pos_left hp s
    have ny : 0 < norm2 y := pos_of_mul_pos_right hp q
    have C0 : 0 ≤ C := by
      by_contra neg
      have : C * (norm2 (ind X) * norm2 (ind X) * norm2 y) < 0 := mul_neg_of_neg_of_pos (not_le.1 neg) (by positivity)
      linarith
    have : 0 ≤ C * Real.sqrt X.card * norm2 y := by positivity
    linarith
  · have : norm2 v * norm2 v ≤ C * Real.sqrt X.card * norm2 y * norm2 v := by
      refine le_trans (le_of_eq (sq _).symm) (t.trans (le_of_eq (by ring)))
    exact le_of_mul_le_mul_right this p

theorem tri_ind (F : Fin n → Equiv.Perm (Fin n)) (X Y Z : Finset (Fin n)) : tri F (ind X) (ind Y) (ind Z) =
    (Discrepancy.numEntries F X Y Z : ℝ) - (X.card : ℝ) * Y.card * Z.card / n := by
  unfold tri
  rw [sum_ind, sum_ind, sum_ind]
  congr 1
  have e : (Discrepancy.numEntries F X Y Z : ℝ) = ∑ r ∈ X, ∑ c ∈ Y, if F r c ∈ Z then (1 : ℝ) else 0 := by
    unfold Discrepancy.numEntries
    rw [card_filter, sum_product]; push_cast; rfl
  rw [e, ← filter_univ_mem X, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rw [← filter_univ_mem Y, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    unfold ind
    by_cases hc : c ∈ Y <;> simp [hr, hc]
  · exact sum_eq_zero fun c _ => by unfold ind; simp [hr]

/-- The trilinear bound contains the discrepancy theorem. -/
theorem discrepancy_of_trilinear (h : TheoremTrilinear) : Discrepancy.TheoremDiscrepancy := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), tendsto_of_imp (fun n F H X Y Z => ?_) hC⟩
  have t := H (ind X) (ind Y) (ind Z)
  rw [tri_ind, norm2_ind, norm2_ind, norm2_ind, ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_mul (by positivity)] at t
  exact t.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

end Spectre
