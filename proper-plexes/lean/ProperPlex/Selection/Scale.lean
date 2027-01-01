module

public import ProperPlex.Selection.Iteration

@[expose] public section

namespace ProperPlex.Selection
open Finset

noncomputable section

/-- A logarithmic integer scale with ample room for the uniform estimates. -/
structure Scale (n r : ℕ) : Prop where
  large : 1000 ≤ r
  lower : r^1000 ≤ n
  upper : 2*n < 2^r

namespace Scale

variable {n r : ℕ} (h : Scale n r)

include h

theorem r_pos : 0 < r := by have := h.large; omega

theorem r1 : 1 < r := by have := h.large; omega

theorem n_pos : 0 < n := (Nat.pow_pos h.r_pos).trans_le h.lower

theorem r_le : r ≤ n :=
  (Nat.le_self_pow (by decide : 1000 ≠ 0) r).trans h.lower

theorem le_pow {a b : ℕ} (hab : a ≤ b) : r^a ≤ r^b := Nat.pow_le_pow_right h.r_pos hab

theorem pow_le {a : ℕ} (ha : a ≤ 1000) : r^a ≤ n := (h.le_pow ha).trans h.lower

theorem pow_step {a b z : ℕ} (hz : z ≤ r) (ha : a < b) : z * r^a ≤ r^b := by
  calc
    _ ≤ r * r^a := Nat.mul_le_mul_right _ hz
    _ = r^(a+1) := by rw [pow_succ']
    _ ≤ _ := h.le_pow ha

theorem pow_budget {a z : ℕ} (hz : z ≤ r) (ha : a < 1000) : z * r^a ≤ n :=
  (h.pow_step hz ha).trans h.lower

theorem reserve_cost {x y : ℕ} (hx : x ≤ r^24) (hy : y ≤ x*x) :
    (r : ℝ)^10 + y ≤ ((r^50 : ℕ) : ℝ) := by
  have hh : r^10 + y ≤ r^50 := by
    calc
      _ ≤ r^48 + (r^24 * r^24) :=
        Nat.add_le_add (h.le_pow (by decide)) (hy.trans (Nat.mul_le_mul hx hx))
      _ = 2*r^48 := by ring
      _ ≤ _ := h.pow_step (by have := h.large; omega) (by decide)
  exact_mod_cast hh

theorem arithmetic_latin : (10000*(8*r^50))^10 ≤ n := by
  have ha : 80000 ≤ r^2 := by nlinarith [h.large]
  have hb : 10000*(8*r^50) ≤ r^52 := by
    calc
      _ = 80000*r^50 := by ring
      _ ≤ r^2*r^50 := Nat.mul_le_mul_right _ ha
      _ = _ := by ring
  calc
    _ ≤ (r^52)^10 := Nat.pow_le_pow_left hb _
    _ = r^520 := by rw [← pow_mul]
    _ ≤ _ := h.pow_le (by decide)

theorem arithmetic_steiner : 10^12 * (8*r^50) ≤ n := by
  have hu : 10^12 * 8 ≤ r^5 :=
    (show 10^12 * 8 ≤ 1000^5 by decide).trans (Nat.pow_le_pow_left h.large _)
  calc
    _ = (10^12*8)*r^50 := by ring
    _ ≤ r^5*r^50 := Nat.mul_le_mul_right _ hu
    _ = r^55 := by ring
    _ ≤ _ := h.pow_le (by decide)

end Scale

end

end ProperPlex.Selection
