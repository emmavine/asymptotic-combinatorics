module

public import RainbowMatchings.Local.Hit

@[expose] public section

/-! Contractions in the second-order two-vertex equation. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {a d c : Fin n} {j : ℕ}

/-- The crossed contraction. -/
def D (s : Fin n) (χ : Coloring n) (c a d : Fin n) : ℝ :=
  ∑ u, ∑ v, t s χ u v c * K s χ a u d v

lemma single_sum (hn : 4 ≤ n) (h : Factorization s χ) (had : a ≠ d) (c : Fin n) :
    |∑ u, ∑ v, t s χ u v c * singleHit s χ c a d u v| ≤ 32/(n:ℝ)^3 := by
  have h₁ := overlap_bound hn h had c
  have h₂ := overlap_bound hn h had.symm c
  have tr (x y : Fin n) :
      ∑ u, t s χ u x c * t s χ y u c = ∑ u, t s χ x u c * t s χ y u c :=
    sum_congr rfl fun u _ => by rw [t_swap h u x]
  simp only [singleHit,mul_add,sum_add_distrib,mul_ite,mul_zero,
    sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true,tr]
  rw [abs_le] at h₁ h₂ ⊢
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith

lemma parallel (hn : 4 ≤ n) (h : Factorization s χ) (c a d : Fin n) :
    ∑ u, ∑ v, t s χ u v c * K s χ a d u v = t s χ a d c / n := by
  have ht := n_pos hn
  calc
    _ = ∑ _u : Fin n, kernel s c (χ a d) / n / n := by
      refine sum_congr rfl fun u _ => ?_
      calc
        _ = (∑ v, kernel s c (χ u v) * kernel s (χ a d) (χ u v)) / n := by
          rw [sum_div]
          refine sum_congr rfl fun v _ => ?_
          rw [K_eq hn h,t_eq h,kernel_swap s (χ u v) c,mul_div_assoc]
        _ = _ := by
          rw [(h.row u).sum_comp (fun z => kernel s c z * kernel s (χ a d) z),kernel_proj hn]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,kernel_swap s c,t_eq h]
      field_simp

lemma covs_sum (hn : 4 ≤ n) (h : Factorization s χ) (c a d : Fin n) :
    ∑ u, ∑ v, t s χ u v c * covs s χ a d u v = t s χ a d c / n + 2 * D s χ c a d := by
  have he : ∑ u, ∑ v, t s χ u v c * K s χ a v d u = D s χ c a d := by
    rw [sum_comm]
    unfold D
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [t_swap h u v]
  simp only [covs,mul_add,sum_add_distrib,parallel hn h,he]
  rw [two_mul,←add_assoc]
  rfl

lemma pairs_sum (hn : 4 ≤ n) (h : Factorization s χ) (hc : c ≠ s) (a d : Fin n) :
    |(∑ u, ∑ v, t s χ u v c * pairs s χ c a d u v) -
      2 * C n * t s χ a d c| ≤ 8/(n:ℝ)^3 := by
  have hp :
      (∑ u, ∑ v, t s χ u v c * (t s χ a d c * t s χ u v c)) = 2 * C n * t s χ a d c := by
    rw [← sq_colour hn h hc]
    simp only [sum_mul]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have he : (∑ u, ∑ v, t s χ u v c * (t s χ a v c * t s χ d u c)) =
      ∑ u, ∑ v, t s χ u v c * (t s χ a u c * t s χ d v c) := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [t_swap h u v]
  simp only [pairs,mul_add,sum_add_distrib,hp,he]
  have h₁ := triple_bound hn h a d c
  rw [abs_le] at h₁ ⊢
  simp only [div_eq_mul_inv] at h₁ ⊢
  constructor <;> linarith

lemma four_sum (hn : 4 ≤ n) (h : Factorization s χ) (hc : c ≠ s) (a d : Fin n) :
    |(∑ u, ∑ v, t s χ u v c * fourTerm s χ c a d u v) -
      (4 * C n * t s χ a d c - t s χ a d c / n - 2 * D s χ c a d)| ≤ 16 / (n:ℝ)^3 := by
  have he : (∑ u, ∑ v, t s χ u v c * fourTerm s χ c a d u v) =
      2 * (∑ u, ∑ v, t s χ u v c * pairs s χ c a d u v) -
      ∑ u, ∑ v, t s χ u v c * covs s χ a d u v := by
    simp only [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [fourTerm]
    ring
  rw [he,covs_sum hn h]
  have hp := pairs_sum hn h hc a d
  rw [abs_le] at hp ⊢
  simp only [div_eq_mul_inv] at hp ⊢
  constructor <;> linarith

end

end RainbowMatchings.Local
