module

public import RainbowMatchings.Local.Tensor

@[expose] public section

/-! A geometric majorant with a truncated power of the dimension. -/

namespace RainbowMatchings.Local

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

/-- Exponents for marked vertices, and for marked vertices plus one colour. -/
def gx (k : ℕ) : ℕ := if k = 0 then 0 else min 3 ((k+3)/3)
def gy (a : ℕ) : ℕ := if a = 2 then 1 else min 3 ((a+4)/3)

def window (n j k : ℕ) : Prop := max 1 k + 2*j ≤ n / 10000000000

def scale (j : ℕ) : ℝ := 1000000 ^ (min j 1000000) * (1/16:ℝ)^j
def cost (n k r : ℕ) : ℝ := (1/128:ℝ)^k * (100000000000 / (n:ℝ))^r
def budget (n j k r : ℕ) : ℝ := scale j * cost n k r
def loss (n k : ℕ) : ℝ := 2097152 * (if k ≤ 11 then (n:ℝ) / 100000000000 else 1)

lemma scale_nonneg (j : ℕ) : 0 ≤ scale j := by unfold scale; positivity
lemma cost_nonneg (n k r : ℕ) : 0 ≤ cost n k r := by unfold cost; positivity
lemma budget_nonneg (n j k r : ℕ) : 0 ≤ budget n j k r :=
  mul_nonneg (scale_nonneg _) (cost_nonneg _ _ _)

lemma loss_nonneg (n k : ℕ) : 0 ≤ loss n k := by unfold loss; split <;> positivity

lemma scale_step (j : ℕ) :
    scale (j+1) = scale j * (1/16) * (if j < 1000000 then 1000000 else 1) := by
  unfold scale
  by_cases hj : j < 1000000
  · rw [if_pos hj, min_eq_left (show j+1 ≤ 1000000 by omega), min_eq_left hj.le,
      pow_succ, pow_succ]
    ring
  · rw [if_neg hj, min_eq_right (show 1000000 ≤ j+1 by omega),
      min_eq_right (le_of_not_gt hj), pow_succ (1/16:ℝ) j, mul_one, mul_assoc]

lemma budget_step (n j k r : ℕ) :
    (1/16:ℝ) * budget n j k r ≤ budget n (j+1) k r := by
  unfold budget
  rw [scale_step]
  have h := mul_nonneg (scale_nonneg j) (cost_nonneg n k r)
  split <;> linarith

lemma zero_cost (hn : 100000000000 ≤ n) (j : ℕ) :
    (n:ℝ) * budget n j 3 1 ≤ ((j:ℝ)+1) * budget n (j+1) 0 0 := by
  have ht := n_pos (show 4 ≤ n by omega)
  have he : (n:ℝ) * budget n j 3 1 = scale j * (100000000000 / 2097152) := by
    unfold budget cost
    field_simp
    ring
  rw [he, budget, cost, pow_zero, pow_zero, one_mul, mul_one, scale_step]
  have h := scale_nonneg j
  have hj : (0:ℝ) ≤ j := by positivity
  split
  · nlinarith
  · rename_i hJ
    have hl : (1000000:ℝ) ≤ j := by exact_mod_cast le_of_not_gt hJ
    nlinarith

lemma cost_more (hn : 100000000000 ≤ n) {k r k' r' : ℕ}
    (hk : k+1 ≤ k') (hr : r ≤ r') :
    cost n k' r' ≤ (1/128:ℝ) * cost n k r := by
  have ht := n_pos (show 4 ≤ n by omega)
  have hn' : (100000000000:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 100000000000 / (n:ℝ) ≤ 1 := (div_le_one ht).mpr hn'
  calc
    _ ≤ cost n (k+1) r :=
      mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
        (pow_le_pow_of_le_one (by positivity) ha hr) (by positivity) (by positivity)
    _ = _ := by unfold cost; rw [pow_succ]; ring

lemma cost_hit (hn : 100000000000 ≤ n) {k r k' r' : ℕ}
    (hk : k ≤ k'+3) (hr : r ≤ r'+1) (hr' : 11 < k → r ≤ r') :
    cost n k' r' ≤ loss n k * cost n k r := by
  have ht := n_pos (show 4 ≤ n by omega)
  have hn' : (100000000000:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 100000000000 / (n:ℝ) ≤ 1 := (div_le_one ht).mpr hn'
  have h₁ : (1/128:ℝ)^k' ≤ 2097152 * (1/128:ℝ)^k := by
    have h := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/128 by norm_num) (by norm_num) hk
    rw [pow_add] at h
    linarith
  have h₂ : (100000000000 / (n:ℝ))^r' ≤
      (if k ≤ 11 then (n:ℝ) / 100000000000 else 1) * (100000000000 / (n:ℝ))^r := by
    split
    · calc
        _ = ((n:ℝ)/100000000000) * (100000000000/(n:ℝ))^(r'+1) := by
          rw [pow_succ]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) ha hr)
          (by positivity)
    · rename_i h
      rw [one_mul]
      exact pow_le_pow_of_le_one (by positivity) ha (hr' (lt_of_not_ge h))
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by unfold loss cost; ring)

lemma budget_more (hn : 100000000000 ≤ n) (j : ℕ) {k r k' r' : ℕ}
    (hk : k+1 ≤ k') (hr : r ≤ r') :
    budget n j k' r' ≤ (1/128:ℝ) * budget n j k r := by
  unfold budget
  exact (mul_le_mul_of_nonneg_left (cost_more hn hk hr) (scale_nonneg j)).trans_eq
    (by ring)

lemma budget_hit (hn : 100000000000 ≤ n) (j : ℕ) {k r k' r' : ℕ}
    (hk : k ≤ k'+3) (hr : r ≤ r'+1) (hr' : 11 < k → r ≤ r') :
    budget n j k' r' ≤ loss n k * budget n j k r := by
  unfold budget
  exact (mul_le_mul_of_nonneg_left (cost_hit hn hk hr hr') (scale_nonneg j)).trans_eq
    (by ring)

lemma loss_bound (hn : 100000000000 ≤ n) {k : ℕ} (hk : k ≤ n / 10000000000) :
    40 * (k:ℝ) / n * loss n k ≤ 1/32 := by
  have ht := n_pos (show 4 ≤ n by omega)
  unfold loss
  split
  · rename_i h
    have hl : (k:ℝ) ≤ 11 := by exact_mod_cast h
    field_simp
    linarith
  · have hl : (k:ℝ) * 10000000000 ≤ n := by
      exact_mod_cast (Nat.le_div_iff_mul_le (show 0 < 10000000000 by decide)).mp hk
    field_simp
    linarith

lemma pay (hn : 100000000000 ≤ n) {j a : ℕ} (hw : window n (j+1) (a+1))
    (r : ℕ) :
    2 * (2 * ((1/128:ℝ) * budget n j (a+1) r)) +
      (4 * a / (n:ℝ)) * (9 * (loss n (a+1) * budget n j (a+1) r)) ≤
      budget n (j+1) (a+1) r := by
  apply le_trans _ (budget_step _ _ _ _)
  have hl := loss_bound hn (show a+1 ≤ n / 10000000000 by unfold window at hw; omega)
  push_cast at hl
  have hb := budget_nonneg n j (a+1) r
  have h₁ := mul_le_mul_of_nonneg_right hl hb
  have h₂ : 0 ≤ ((4 * (a:ℝ) + 40) / n) * loss n (a+1) * budget n j (a+1) r :=
    mul_nonneg (mul_nonneg (by positivity) (loss_nonneg _ _)) hb
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end

end RainbowMatchings.Local
