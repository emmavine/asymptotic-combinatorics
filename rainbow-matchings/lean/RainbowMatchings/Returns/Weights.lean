module

public import RainbowMatchings.Local.Radius

@[expose] public section

/-! Geometric weights with an arbitrary cap on the power of the dimension. -/

namespace RainbowMatchings.Returns

open Finset Local
open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

/-- The window and the prefactor are those of the basic marked estimates. -/
def dimCost (H : ℕ) : ℝ := 100000000000 * ((H:ℝ)+1)
def expo (H k : ℕ) := min H ((k+2)/3)
def weight (H n k : ℕ) : ℝ := (1/128:ℝ)^k * (dimCost H / n)^expo H k
def allowance (H n j k : ℕ) : ℝ := scale j * weight H n k
def hitFactor (H n k : ℕ) : ℝ :=
  2097152 * (if k ≤ 3*H+2 then (n:ℝ) / dimCost H else 1)

def major (H : ℕ) : ℝ := base * (dimCost H)^H

variable {H k l : ℕ}

lemma dimCost_ge (H : ℕ) : 1 ≤ dimCost H := by unfold dimCost; linarith [Nat.cast_nonneg (α := ℝ) H]

lemma dimCost_pos (H : ℕ) : 0 < dimCost H := lt_of_lt_of_le zero_lt_one (dimCost_ge H)

lemma major_ge (H : ℕ) : 1 ≤ major H :=
  one_le_mul_of_one_le_of_one_le base_ge (one_le_pow₀ (dimCost_ge H))

lemma weight_nonneg (H n k : ℕ) : 0 ≤ weight H n k := by
  have := dimCost_pos H
  unfold weight
  positivity

lemma allowance_nonneg (H n j k : ℕ) : 0 ≤ allowance H n j k :=
  mul_nonneg (scale_nonneg _) (weight_nonneg _ _ _)

lemma hitFactor_nonneg (H n k : ℕ) : 0 ≤ hitFactor H n k := by
  have := dimCost_pos H
  unfold hitFactor
  split <;> positivity

lemma allowance_zero (H n j : ℕ) : allowance H n j 0 = scale j := by
  simp [allowance, weight, expo]

lemma allowance_step (H n j k : ℕ) :
    (1/16:ℝ) * allowance H n j k ≤ allowance H n (j+1) k := by
  have hs : (1/16:ℝ) * scale j ≤ scale (j+1) := by
    simpa only [budget, cost, pow_zero, mul_one] using budget_step n j 0 0
  rw [allowance, allowance, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (weight_nonneg _ _ _)

lemma ratio_le (hn : 100000000000*(H+1) ≤ n) : dimCost H / n ≤ 1 := by
  apply (div_le_one (n_pos (by omega : 4 ≤ n))).mpr
  unfold dimCost
  exact_mod_cast hn

lemma miss_weight (hn : 100000000000*(H+1) ≤ n) (hk : k+1 ≤ l) :
    weight H n l ≤ (1/128:ℝ) * weight H n k := by
  have hd := dimCost_pos H
  have he : expo H k ≤ expo H l := by unfold expo; omega
  calc
    _ ≤ (1/128:ℝ)^(k+1) * (dimCost H / n)^expo H k :=
      mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
        (pow_le_pow_of_le_one (by positivity) (ratio_le hn) he) (by positivity) (by positivity)
    _ = _ := by unfold weight; rw [pow_succ]; ring

lemma hit_weight (hn : 100000000000*(H+1) ≤ n) (hk : k ≤ l+3) :
    weight H n l ≤ hitFactor H n k * weight H n k := by
  have ht := n_pos (show 4 ≤ n by omega)
  have hd := dimCost_pos H
  have hp : (1/128:ℝ)^l ≤ 2097152 * (1/128:ℝ)^k := by
    have h := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/128 by norm_num) (by norm_num) hk
    rw [pow_add] at h
    linarith
  have he : (dimCost H / n)^expo H l ≤
      (if k ≤ 3*H+2 then (n:ℝ) / dimCost H else 1) * (dimCost H / n)^expo H k := by
    split
    · calc
        _ = ((n:ℝ) / dimCost H) * (dimCost H / n)^(expo H l+1) := by
          rw [pow_succ]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
          (by positivity) (ratio_le hn) (by unfold expo; omega)) (by positivity)
    · rw [one_mul]
      exact pow_le_pow_of_le_one (by positivity) (ratio_le hn) (by unfold expo; omega)
  exact (mul_le_mul hp he (by positivity) (by positivity)).trans_eq (by unfold hitFactor weight; ring)

lemma miss_allowance (hn : 100000000000*(H+1) ≤ n) (j : ℕ) (hk : k+1 ≤ l) :
    allowance H n j l ≤ (1/128:ℝ) * allowance H n j k := by
  unfold allowance
  exact (mul_le_mul_of_nonneg_left (miss_weight hn hk) (scale_nonneg j)).trans_eq (by ring)

lemma hit_allowance (hn : 100000000000*(H+1) ≤ n) (j : ℕ) (hk : k ≤ l+3) :
    allowance H n j l ≤ hitFactor H n k * allowance H n j k := by
  unfold allowance
  exact (mul_le_mul_of_nonneg_left (hit_weight hn hk) (scale_nonneg j)).trans_eq (by ring)

lemma hit_cost (hn : 100000000000*(H+1) ≤ n) (hk : k ≤ n / 10000000000) :
    40 * (k:ℝ) / n * hitFactor H n k ≤ 1/32 := by
  have ht := n_pos (show 4 ≤ n by omega)
  have hd := dimCost_pos H
  unfold hitFactor
  split
  · rename_i h
    have hl : (k:ℝ) ≤ 3*H+2 := by exact_mod_cast h
    field_simp
    unfold dimCost
    linarith [Nat.cast_nonneg (α := ℝ) H]
  · have hl : (k:ℝ) * 10000000000 ≤ n := by
      exact_mod_cast (Nat.le_div_iff_mul_le (show 0 < 10000000000 by decide)).mp hk
    field_simp
    linarith

lemma allowance_pay (hn : 100000000000*(H+1) ≤ n) (j : ℕ) (hk : k ≤ n / 10000000000) :
    4*((1/128:ℝ)*allowance H n j k) +
      40*(k:ℝ)/n*(hitFactor H n k*allowance H n j k) ≤ allowance H n (j+1) k := by
  apply le_trans _ (allowance_step _ _ _ _)
  rw [← mul_assoc, ← mul_assoc (40*(k:ℝ)/n), ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (allowance_nonneg _ _ _ _)
  linarith only [hit_cost hn hk]

lemma allowance_small (hn : 4 ≤ n) (j : ℕ) {r : ℕ} (hr : r ≤ expo H k) :
    allowance H n j k ≤ major H * (1/16:ℝ)^j / (n:ℝ)^r := by
  have ht : (1:ℝ) ≤ n := by linarith [n_four hn]
  have hd := dimCost_pos H
  have hb : 0 ≤ base := le_trans zero_le_one base_ge
  have hs : scale j ≤ base * (1/16:ℝ)^j := by
    simpa only [budget, cost, pow_zero, mul_one, R, div_one] using
      budget_small hn j 0 0 0 (by decide) (by decide)
  have hp : (1/128:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he : (dimCost H / n)^expo H k ≤ (dimCost H)^H / (n:ℝ)^r := by
    rw [div_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_right₀ (dimCost_ge _) (min_le_left _ _))
      (by have := n_pos hn; positivity) (pow_le_pow_right₀ ht hr)
  calc
    _ ≤ (base * (1/16:ℝ)^j) * (1 * ((dimCost H)^H / (n:ℝ)^r)) :=
      mul_le_mul hs (mul_le_mul hp he (by positivity) (by norm_num))
        (weight_nonneg _ _ _) (by positivity)
    _ = _ := by unfold major; ring

end

end RainbowMatchings.Returns
