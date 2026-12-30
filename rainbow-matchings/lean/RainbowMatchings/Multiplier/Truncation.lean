module

public import RainbowMatchings.Multiplier.Majorants

@[expose] public section

/-! The last two terms measure the whole defect of the truncated recurrence. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace OrderPoly

def partialSum (h j : ℕ) (t : ℝ) : ℝ := ∑ r ∈ range (h+1), p r j * t^r

def denominator (j : ℕ) (t : ℝ) : ℝ := 1 - A j*t + B j*t^2

theorem origin (h : ℕ) (t : ℝ) : partialSum h 0 t = 1 := by
  induction h with
  | zero => simp [partialSum,initial]
  | succ h ih =>
    rw [partialSum,sum_range_succ,empty,zero_mul,add_zero]
    exact ih

theorem backward (r j : ℕ) :
    p (r+1) j - p (r+1) (j+1) = p r j - A j * p r (j+1) + B j * prev r (j+1) := by
  linarith [difference r j]

theorem defect (h j : ℕ) (t : ℝ) :
    denominator j t * partialSum h (j+1) t - (1-t) * partialSum h j t =
    t^(h+1) * (p (h+1) j - p (h+1) (j+1) + t * (B j * p h (j+1))) := by
  induction h with
  | zero =>
    rw [backward]
    simp only [prev,partialSum,Nat.zero_add,sum_range_one,initial,pow_zero,pow_one,denominator]
    ring
  | succ h ih =>
    have hs (i : ℕ) : partialSum (h+1) i t = partialSum h i t + p (h+1) i * t^(h+1) :=
      sum_range_succ _ _
    rw [hs,hs,backward,prev]
    unfold denominator at *
    rw [pow_succ t (h+1)]
    linear_combination ih

theorem safe (n j : ℕ) (hj : 16*(j+1) ≤ n) :
    1/2 ≤ denominator j (n:ℝ)⁻¹ := by
  have hn : (0:ℝ) < n := by exact_mod_cast show 0 < n by omega
  have h : 16*((j:ℝ)+1) ≤ n := by exact_mod_cast hj
  have h₁ : A j * (n:ℝ)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hn,A]
    linarith
  have h₂ : 0 ≤ B j * ((n:ℝ)⁻¹)^2 := by unfold B; positivity
  unfold denominator
  linarith

theorem exact_step (n j : ℕ) (hj : 16*(j+1) ≤ n) :
    denominator j (n:ℝ)⁻¹ * D n (j+1) = (1 - (n:ℝ)⁻¹) * D n j := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast show 2 ≤ n by omega
  have hp : (0:ℝ) < n := by linarith
  have hm : (0:ℝ) < n-1 := by linarith
  have he : denominator j (n:ℝ)⁻¹ =
      (1-(n:ℝ)⁻¹)*(1-((3*(j:ℝ)+1)/n - 2*(j:ℝ)^2/(n*(n-1:ℝ)))) := by
    unfold denominator A B
    field_simp
    ring
  have hu := Factors.increment hj
  rw [he,mul_assoc]
  congr 1
  linear_combination hu

end OrderPoly

end

end RainbowMatchings
