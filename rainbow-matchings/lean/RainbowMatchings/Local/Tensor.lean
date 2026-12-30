module

public import RainbowMatchings.Coefficients

@[expose] public section

/-! A centred matrix on the colours and the three zero-sum identities. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

/-- The extra symbol has a zero row and column. -/
def kernel (s a c : Fin n) : ℝ :=
  if a = s ∨ c = s then 0 else
    ((if a = c then (1:ℝ) else 0) - 1 / ((n:ℝ)-1)) / n

lemma n_four (hn : 4 ≤ n) : (4:ℝ) ≤ n := by exact_mod_cast hn

lemma n_pos (hn : 4 ≤ n) : (0:ℝ) < n := by linarith [n_four hn]

lemma pred_pos (hn : 4 ≤ n) : (0:ℝ) < (n:ℝ)-1 := by linarith [n_four hn]

lemma diag_iff (h : Factorization s χ) (x y : Fin n) : χ x y = s ↔ x = y := by
  rw [← h.diag x]
  exact ⟨fun hxy => ((h.row x).injective hxy).symm, fun hxy => hxy ▸ rfl⟩

lemma t_eq (h : Factorization s χ) (x y c : Fin n) :
    t s χ x y c = kernel s (χ x y) c := by
  simp only [t, kernel, diag_iff h]

@[simp] lemma t_diag (s : Fin n) (χ : Coloring n) (x c : Fin n) :
    t s χ x x c = 0 := by simp [t]

@[simp] lemma t_extra (s : Fin n) (χ : Coloring n) (x y : Fin n) :
    t s χ x y s = 0 := by simp [t]

lemma t_swap (h : Factorization s χ) (x y c : Fin n) :
    t s χ x y c = t s χ y x c := by rw [t_eq h, t_eq h, h.symm x y]

@[simp] lemma kernel_extra (s x : Fin n) : kernel s x s = 0 := by simp [kernel]

@[simp] lemma kernel_extra_left (s x : Fin n) : kernel s s x = 0 := by simp [kernel]

lemma kernel_swap (s x y : Fin n) : kernel s x y = kernel s y x := by
  simp only [kernel, or_comm (a := x = s), eq_comm (a := x) (b := y)]

lemma card_active (s : Fin n) (hn : 4 ≤ n) :
    ((univ.erase s).card : ℝ) = (n:ℝ)-1 := by
  rw [card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

lemma kernel_eval {a : Fin n} (ha : a ≠ s) (f : Fin n → ℝ) :
    (∑ z, kernel s a z * f z) =
      (f a - (1 / ((n:ℝ)-1)) * ∑ z ∈ univ.erase s, f z) / n := by
  rw [← add_sum_erase _ _ (mem_univ s), kernel_extra, zero_mul, zero_add]
  calc
    _ = ∑ z ∈ univ.erase s,
          ((if a = z then f z else 0) - 1 / ((n:ℝ)-1) * f z) / n := by
      refine sum_congr rfl fun z hz => ?_
      have hzs := (mem_erase.mp hz).1
      by_cases haz : a = z <;> simp [kernel, ha, hzs, haz, sub_mul, div_mul_eq_mul_div]
    _ = _ := by
      rw [← sum_div, sum_sub_distrib, ← mul_sum, sum_ite_eq_of_mem _ a _ (by simp [ha])]

lemma kernel_sum (hn : 4 ≤ n) (s a : Fin n) : ∑ z, kernel s a z = 0 := by
  by_cases ha : a = s
  · simp [ha]
  have hp := (pred_pos hn).ne'
  simpa only [mul_one, sum_const, nsmul_eq_mul, card_active s hn, div_mul_cancel₀ _ hp, sub_self, zero_div] using kernel_eval ha (fun _ => 1)

lemma sum_c (hn : 4 ≤ n) (h : Factorization s χ) (x y : Fin n) :
    ∑ c, t s χ x y c = 0 := by simp only [t_eq h, kernel_sum hn]

lemma sum_y (hn : 4 ≤ n) (h : Factorization s χ) (x c : Fin n) :
    ∑ y, t s χ x y c = 0 := by
  simp only [t_eq h, kernel_swap s _ c]
  exact ((h.row x).sum_comp (kernel s c)).trans (kernel_sum hn s c)

lemma sum_x (hn : 4 ≤ n) (h : Factorization s χ) (y c : Fin n) :
    ∑ x, t s χ x y c = 0 := by
  simp only [t_swap h _ y, sum_y hn h]

lemma kernel_proj (hn : 4 ≤ n) (s a d : Fin n) :
    ∑ z, kernel s a z * kernel s d z = kernel s a d / n := by
  by_cases ha : a = s
  · simp [ha]
  rw [kernel_eval ha (kernel s d)]
  have he : ∑ z ∈ univ.erase s, kernel s d z = 0 := by
    simpa using (add_sum_erase _ (kernel s d) (mem_univ s)).trans (kernel_sum hn s d)
  rw [he, mul_zero, sub_zero, kernel_swap s d a]

lemma abs_kernel (hn : 4 ≤ n) (s a c : Fin n) : |kernel s a c| ≤ 1 / (n:ℝ) := by
  have ht := n_pos hn
  have hp := pred_pos hn
  have h0 : 0 ≤ 1 / ((n:ℝ)-1) := by positivity
  have h1 : 1 / ((n:ℝ)-1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [n_four hn])
  unfold kernel
  split_ifs <;> rw [abs_le] <;> constructor <;> field_simp <;> linarith [n_four hn]

lemma kernel_small (hn : 4 ≤ n) {a c : Fin n} (hac : a ≠ c) :
    |kernel s a c| ≤ 1 / ((n:ℝ)-1) / n := by
  have ht := n_pos hn
  have hp := pred_pos hn
  unfold kernel
  split_ifs with h
  · rw [abs_zero]
    positivity
  · rw [zero_sub, neg_div, abs_neg, abs_of_nonneg (by positivity)]

lemma kernel_mass (hn : 4 ≤ n) (s a : Fin n) :
    ∑ c, |kernel s a c| ≤ 2 / (n:ℝ) := by
  have ht := n_pos hn
  have hp := pred_pos hn
  rw [← add_sum_erase _ _ (mem_univ a)]
  calc
    _ ≤ 1 / (n:ℝ) + ∑ _c ∈ univ.erase a, 1 / ((n:ℝ)-1) / n :=
      add_le_add (abs_kernel hn _ _ _) (sum_le_sum fun c hc =>
        kernel_small hn (Ne.symm (mem_erase.mp hc).1))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_active a hn]; field_simp; ring

lemma t_abs (hn : 4 ≤ n) (h : Factorization s χ) (x y c : Fin n) :
    |t s χ x y c| ≤ 1 / (n:ℝ) := by rw [t_eq h]; exact abs_kernel hn _ _ _

lemma mass_c (hn : 4 ≤ n) (h : Factorization s χ) (x y : Fin n) :
    ∑ c, |t s χ x y c| ≤ 2 / (n:ℝ) := by
  simp only [t_eq h]
  exact kernel_mass hn s _

lemma mass_y (hn : 4 ≤ n) (h : Factorization s χ) (x c : Fin n) :
    ∑ y, |t s χ x y c| ≤ 2 / (n:ℝ) := by
  simp only [t_eq h, kernel_swap s _ c]
  exact ((h.row x).sum_comp (fun z => |kernel s c z|)).trans_le (kernel_mass hn s c)

lemma mass_x (hn : 4 ≤ n) (h : Factorization s χ) (y c : Fin n) :
    ∑ x, |t s χ x y c| ≤ 2 / (n:ℝ) := by
  simp only [t_swap h _ y]
  exact mass_y hn h y c

lemma mass_xy (hn : 4 ≤ n) (h : Factorization s χ) (c : Fin n) :
    ∑ x, ∑ y, |t s χ x y c| ≤ 2 := by
  have ht := n_pos hn
  calc
    _ ≤ ∑ _x : Fin n, 2 / (n:ℝ) := sum_le_sum fun x _ => mass_y hn h x c
    _ = _ := by simp; field_simp

lemma mass_yc (hn : 4 ≤ n) (h : Factorization s χ) (x : Fin n) :
    ∑ y, ∑ c, |t s χ x y c| ≤ 2 := by
  have ht := n_pos hn
  calc
    _ ≤ ∑ _y : Fin n, 2 / (n:ℝ) := sum_le_sum fun y _ => mass_c hn h x y
    _ = _ := by simp; field_simp

lemma mass_xyz (hn : 4 ≤ n) (h : Factorization s χ) :
    ∑ x, ∑ y, ∑ c, |t s χ x y c| ≤ 2 * n := by
  calc
    _ ≤ ∑ _x : Fin n, (2:ℝ) := sum_le_sum fun x _ => mass_yc hn h x
    _ = _ := by simp [mul_comm]

end

end RainbowMatchings.Local
