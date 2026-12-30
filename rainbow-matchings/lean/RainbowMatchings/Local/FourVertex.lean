module

public import RainbowMatchings.Local.FourColour

@[expose] public section

/-! Four marked vertices and the three decompositions into pairs. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

variable {a d u v : Fin n} {j : ℕ}

lemma one_row (hn : 4 ≤ n) (h : Factorization s χ) (x y : Fin n)
    (f : Fin n → ℝ) {r : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ c, |f c| ≤ a * R n j r) :
    |∑ c, t s χ x y c * f c| ≤ 2 * a * R n j (r+1) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ (∑ c, |t s χ x y c|) * (a * R n j r) := by
      rw [sum_mul]
      simp only [abs_mul]
      exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hf c) (abs_nonneg _)
    _ ≤ (2/(n:ℝ)) * (a * R n j r) :=
      mul_le_mul_of_nonneg_right (mass_c hn h x y) (mul_nonneg ha (R_nonneg _ _ _))
    _ = _ := by rw [← R_div]; ring

lemma pair_cov (w : Work s χ j) (x y : Fin n) (huv : u ≠ v) :
    |(∑ c, t s χ x y c * -Y s χ j c {u,v}) + K s χ x y u v * back (b s χ) 1 j| ≤
      4000 * R n j 3 := by
  have he := one_row w.four w.fac x y
    (fun c => Y s χ j c {u,v} - t s χ u v c * back (b s χ) 1 j)
    (show (0:ℝ) ≤ 2000 by norm_num) (Y_pair w huv)
  simp only [mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul] at he
  simp only [mul_neg,sum_neg_distrib,K]
  rw [abs_le] at he ⊢
  constructor <;> linarith

lemma three_internal_main (w : Work s χ j) (q : Four a d u v) :
    |(∑ y ∈ ({d,u,v} : VSet n), ∑ c, t s χ a y c *
      -Y s χ j c (({d,u,v} : VSet n).erase y)) + covs s χ a d u v * back (b s χ) 1 j| ≤
      12000 * R n j 3 := by
  have h₁ := pair_cov w a d q.uv
  have h₂ := pair_cov w a u q.dv
  have h₃ := pair_cov w a v q.du
  simp only [sum_insert (by simp [q.du,q.dv] : d ∉ ({u,v} : VSet n)),
    sum_insert (by simp [q.uv] : u ∉ ({v} : VSet n)), sum_singleton, covs]
  simp only [erase_insert_of_ne q.du,erase_insert_of_ne q.dv,erase_insert_of_ne q.uv,
    erase_insert (by simp [q.du,q.dv] : d ∉ ({u,v} : VSet n)),
    erase_insert (by simp [q.uv] : u ∉ ({v} : VSet n)), erase_singleton, insert_empty_eq]
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

lemma outside_products (w : Work s χ j) (q : Four a d u v) :
    |∑ y, ∑ c, t s χ a y c * (-2 * pairs s χ c y d u v * back (b s χ) 2 j)| ≤
      12288 * R n j 3 := by
  have he :
      |∑ y, ∑ c, t s χ a y c * pairs s χ c y d u v| ≤ 24 / (n:ℝ)^3 := by
    have h₁ := overlap_triple w.four w.fac q.ad u v
    have h₂ := overlap_triple w.four w.fac q.au d v
    have h₃ := overlap_triple w.four w.fac q.av d u
    have hp (y c : Fin n) : pairs s χ c y d u v =
        t s χ d y c * t s χ u v c + t s χ u y c * t s χ d v c +
          t s χ v y c * t s χ d u c := by
      rw [pairs,t_swap w.fac y d,t_swap w.fac y u,t_swap w.fac y v]
    simp only [hp,mul_add,sum_add_distrib]
    rw [abs_le] at h₁ h₂ h₃ ⊢
    simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
    constructor <;> linarith
  have hm := mul_R he (w.back 2)
  calc
    _ = |-2 * ((∑ y, ∑ c, t s χ a y c * pairs s χ c y d u v) * back (b s χ) 2 j)| := by
      congr 1
      simp only [sum_mul,mul_sum]
      exact sum_congr rfl fun y _ => sum_congr rfl fun c _ => by ring
    _ ≤ _ := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith

lemma outer_pair_bound (w : Work s χ j) (c y d u v : Fin n) :
    |-2 * pairs s χ c y d u v * back (b s χ) 2 j| ≤ 1536 * R n j 2 := by
  have he := mul_R (pairs_abs w.four w.fac c y d u v) (w.back 2)
  rw [mul_assoc, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

lemma X_four (w : Work s χ j) (q : Four a d u v) :
    |X s χ j {a,d,u,v} + covs s χ a d u v * back (b s χ) 2 j| ≤
      60000000000 * R n j 3 := by
  cases j with
  | zero =>
    simp only [X_zero,insert_ne_empty,if_false,back_zero,mul_zero,add_zero,abs_zero]
    exact mul_nonneg (by norm_num) (R_nonneg _ _ _)
  | succ j =>
    have hS : ({d,u,v} : VSet n).card = 3 := by simp [q.du,q.dv,q.uv]
    have he := vertex_internal w.prev {d,u,v} a (by simp [q.ad,q.au,q.av])
      (fun y c => -2 * pairs s χ c y d u v * back (b s χ) 2 j)
      (fun y c => -Y s χ j c (({d,u,v} : VSet n).erase y)) 2
      (show (0:ℝ) ≤ 250000001 by norm_num) (show (0:ℝ) ≤ 1541 by norm_num)
      (by
        intro y c hay hy
        have hy' : y ∉ ({a,d,u,v} : VSet n) :=
          fun h => (mem_insert.mp h).elim hay.symm hy
        have hq : Four y d u v := by
          simp only [mem_insert,mem_singleton,not_or] at hy
          exact ⟨hy.1,hy.2.1,hy.2.2,q.du,q.dv,q.uv⟩
        have h₁ := Y_four w.prev hq c
        have hc : ({y,a,d,u,v} : VSet n).card = 5 := by
          rw [card_insert_of_notMem hy',q.card]
        have h₂ := w.prev.Y c {y,a,d,u,v} 3 (by omega) (by rw [hc]; decide)
        rw [abs_le] at h₁ h₂ ⊢
        constructor <;> linarith)
      (by
        intro y c hay hy
        have hc : (({a,d,u,v} : VSet n).erase y).card = 3 := by
          rw [card_erase_of_mem (mem_insert_of_mem hy),q.card]
        have h₁ := w.prev.Y c (({a,d,u,v} : VSet n).erase y) 2 (by rw [hc]; decide) (by rw [hc]; decide)
        have h₂ := w.prev.Y c {a,d,u,v} 2 (by rw [q.card]; decide) (by rw [q.card]; decide)
        have h₃ := w.prev.Y c {d,u,v} 2 (by omega) (by rw [hS]; decide)
        have h₄ := outer_pair_bound w.prev c y d u v
        rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
        constructor <;> linarith)
    have hi := three_internal_main w.prev q
    have ho := outside_products w.prev q
    rw [hS,Nat.cast_ofNat] at he
    rw [R_step n j 3] at he hi ho
    rw [back_succ (b s χ) 1]
    rw [abs_le] at he hi ho ⊢
    constructor <;> linarith [R_nonneg n (j+1) 3]

def fourTerm (s : Fin n) (χ : Coloring n) (c a d u v : Fin n) : ℝ :=
  2 * pairs s χ c a d u v - covs s χ a d u v

lemma Z_four (w : Work s χ j) (q : Four a d u v) (c : Fin n) :
    |Z s χ j c {a,d,u,v} - fourTerm s χ c a d u v * back (b s χ) 2 j| ≤
      60250000000 * R n j 3 := by
  have hx := X_four w q
  have hy := Y_four w q c
  rw [Z, fourTerm]
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

lemma fourTerm_bound (w : Work s χ j) (c a d u v : Fin n) :
    |fourTerm s χ c a d u v * back (b s χ) 2 j| ≤ 2304 * R n j 2 := by
  have hx := mul_R (covs_abs w.four w.fac a d u v) (w.back 2)
  have hy := mul_R (pairs_abs w.four w.fac c a d u v) (w.back 2)
  rw [fourTerm]
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

end

end RainbowMatchings.Local
