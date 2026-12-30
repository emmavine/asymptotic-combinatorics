module

public import RainbowMatchings.Local.Bounds

@[expose] public section

/-! Covariances, quadratic masses and the number of cycles. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

/-- The covariance of two colour rows. -/
def K (s : Fin n) (χ : Coloring n) (a d u v : Fin n) : ℝ :=
  ∑ c, t s χ a d c * t s χ u v c

def V (n : ℕ) : ℝ := ((n:ℝ)-2) / (n:ℝ)^2
def C (n : ℕ) : ℝ := ((n:ℝ)-2) / (2*(n:ℝ)*((n:ℝ)-1))

lemma K_eq (hn : 4 ≤ n) (h : Factorization s χ) (a d u v : Fin n) :
    K s χ a d u v = kernel s (χ a d) (χ u v) / n := by
  simp only [K,t_eq h,kernel_proj hn]

lemma K_abs (hn : 4 ≤ n) (h : Factorization s χ) (a d u v : Fin n) :
    |K s χ a d u v| ≤ 1 / (n:ℝ)^2 := by
  rw [K_eq hn h, abs_div, abs_of_pos (n_pos hn)]
  exact (div_le_div_of_nonneg_right (abs_kernel hn _ _ _)
    (n_pos hn).le).trans_eq (by ring)

lemma K_flip (h : Factorization s χ) (a d u v : Fin n) :
    K s χ a d u v = K s χ d a u v := by
  simp only [K,t_swap h a d]

lemma K_flip' (h : Factorization s χ) (a d u v : Fin n) :
    K s χ a d u v = K s χ a d v u := by
  simp only [K,t_swap h u v]

lemma K_exchange (s : Fin n) (χ : Coloring n) (a d u v : Fin n) :
    K s χ a d u v = K s χ u v a d := by
  unfold K
  exact sum_congr rfl fun c _ => mul_comm _ _

lemma kernel_sq (hn : 4 ≤ n) {a : Fin n} (ha : a ≠ s) :
    ∑ c, kernel s a c ^ 2 = (1-1/((n:ℝ)-1))/(n:ℝ)^2 := by
  simp only [sq, kernel_proj hn]
  simp only [kernel, ha, or_self, if_false, if_true]
  ring

lemma sq_c (hn : 4 ≤ n) (h : Factorization s χ) {x y : Fin n} (hxy : x ≠ y) :
    ∑ c, t s χ x y c ^ 2 = (1-1/((n:ℝ)-1))/(n:ℝ)^2 := by
  simp only [t_eq h]
  exact kernel_sq hn (mt (diag_iff h x y).mp hxy)

lemma sq_y (hn : 4 ≤ n) (h : Factorization s χ) (x : Fin n) {c : Fin n} (hc : c ≠ s) :
    ∑ y, t s χ x y c ^ 2 = (1-1/((n:ℝ)-1))/(n:ℝ)^2 := by
  simp only [t_eq h, kernel_swap s _ c]
  exact ((h.row x).sum_comp (fun a => kernel s c a ^ 2)).trans (kernel_sq hn hc)

lemma sq_vertex (hn : 4 ≤ n) (h : Factorization s χ) (x : Fin n) :
    ∑ y, ∑ c, t s χ x y c ^ 2 = V n := by
  have ht := n_pos hn
  have hp := pred_pos hn
  rw [← add_sum_erase _ _ (mem_univ x)]
  simp only [t_diag, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero, zero_add]
  calc
    _ = ∑ _y ∈ univ.erase x, (1-1/((n:ℝ)-1))/(n:ℝ)^2 :=
      sum_congr rfl fun _ hy => sq_c hn h (mem_erase.mp hy).1.symm
    _ = V n := by
      rw [sum_const, nsmul_eq_mul, card_active x hn, V]
      field_simp
      ring

lemma sq_colour (hn : 4 ≤ n) (h : Factorization s χ) {c : Fin n} (hc : c ≠ s) :
    ∑ u, ∑ v, t s χ u v c ^ 2 = 2 * C n := by
  have ht := n_pos hn
  have hp := pred_pos hn
  simp only [sq_y hn h _ hc, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, C]
  field_simp
  ring

lemma sq_total (hn : 4 ≤ n) (h : Factorization s χ) :
    ∑ x, ∑ y, ∑ c, t s χ x y c ^ 2 = 1 - 2 / (n:ℝ) := by
  have ht := n_pos hn
  simp only [sq_vertex hn h, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, V]
  field_simp

lemma row_test (h : Factorization s χ) (a c : Fin n) :
    ∑ v, (if c = χ a v then (1:ℝ) else 0) = 1 := by
  exact ((h.row a).sum_comp (fun d => if c = d then (1:ℝ) else 0)).trans (by simp)

def cyc (χ : Coloring n) (a d u v : Fin n) : ℝ :=
  if a ≠ d ∧ u ≠ v ∧ a ≠ u ∧ d ≠ v ∧ a ≠ v ∧ d ≠ u ∧
      χ a d = χ u v ∧ χ a u = χ d v then 1 else 0

lemma gamma_bound (hn : 4 ≤ n) (h : Factorization s χ) : |gamma χ| ≤ 1 := by
  have ht := n_pos hn
  have hk : ∑ a, ∑ d, ∑ u, ∑ v, cyc χ a d u v ≤ (n:ℝ)^3 := by
    calc
      _ ≤ ∑ a, ∑ d, ∑ u, ∑ v, if χ a d = χ u v then (1:ℝ) else 0 := by
        refine sum_le_sum fun a _ => sum_le_sum fun d _ => sum_le_sum fun u _ =>
          sum_le_sum fun v _ => ?_
        unfold cyc
        split
        · rename_i h'
          rw [if_pos h'.2.2.2.2.2.2.1]
        · split <;> norm_num
      _ = _ := by
        simp only [row_test h, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
        ring
  have h0 : 0 ≤ ∑ a, ∑ d, ∑ u, ∑ v, cyc χ a d u v := by
    refine sum_nonneg fun a _ => sum_nonneg fun d _ => sum_nonneg fun u _ =>
      sum_nonneg fun v _ => ?_
    unfold cyc
    split <;> norm_num
  change |(∑ a, ∑ d, ∑ u, ∑ v, cyc χ a d u v) / 8 / (n:ℝ)^3| ≤ 1
  rw [abs_of_nonneg (by positivity)]
  apply (div_le_one (by positivity : 0 < (n:ℝ)^3)).mpr
  linarith

end

end RainbowMatchings.Local
