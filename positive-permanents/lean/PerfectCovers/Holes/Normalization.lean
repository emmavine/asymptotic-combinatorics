module

public import PerfectCovers.Holes.Skeleton
public import PerfectCovers.Upper.Factors
public import NearTransversals.LatinEstimates

@[expose] public section

/-! The weighted estimate and the loss incurred by deletion and change of order. -/

namespace PerfectCovers.Holes

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {m : ℕ}

theorem perfect_factor (hm : 0 < m) :
    latinFactor m m = (m.factorial:ℝ)^2 / (m:ℝ)^m := by
  have hf := Nat.factorial_pos m
  unfold latinFactor NearTransversals.falling
  rw [Nat.descFactorial_self]
  field_simp

theorem weighted_near : WeightedNear := by
  obtain ⟨A,hA,M,hM,h⟩ := weighted_estimate NearSize
  refine ⟨1 + A,by positivity,M,hM,?_⟩
  intro m hm W hw
  have hm' : 0 < m := hM.trans hm
  have hk : m-1 < m := by omega
  have hf := latinFactor_pos hk
  have hκ : 0 ≤ kappa W := by unfold kappa; positivity
  have hu : weightedMain W (m-1) ≤ latinFactor m (m-1) := by
    refine mul_le_of_le_one_right hf.le (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have he : 0 ≤ weightedMain W (m-1) := mul_nonneg hf.le (Real.exp_pos _).le
  have hr : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast hm')
  have ha : A / Real.sqrt m ≤ A := div_le_self hA.le hr
  have hbound := (le_abs_self _).trans (h m hm W hw _ hk rfl)
  calc
    permanent W (m-1) ≤ (1 + A / Real.sqrt m) * weightedMain W (m-1) := by linarith
    _ ≤ (1 + A) * latinFactor m (m-1) :=
      mul_le_mul (add_le_add_right ha 1) hu he (by positivity)
    _ = _ := by rw [Upper.latin_factor hm',mul_assoc]

theorem power_le_exp (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / m)^m ≤ Real.exp x := by
  have h : 1 + x / m ≤ Real.exp (x / m) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have ht := pow_le_pow_left₀ (by positivity) h m
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (show (m:ℝ) ≠ 0 by positivity)] at ht
  exact ht

theorem losses (hm : 0 < m) {d b : ℕ} (hdb : d ≤ b) :
    scale m d ^ m * ((↑(m+d) : ℝ) / m)^m ≤ Real.exp (4*b) := by
  have h : (↑(m+d) : ℝ) / m = 1 + (d:ℝ) / m := by
    rw [Nat.cast_add,add_div,div_self (by positivity)]
  have hs : scale m d ^ m ≤ Real.exp (3*d) := power_le_exp hm (by positivity)
  have hp := power_le_exp hm (Nat.cast_nonneg (α := ℝ) d)
  rw [h]
  refine (mul_le_mul hs hp (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [show (d:ℝ) ≤ b by exact_mod_cast hdb]

theorem normalize : Normalize := by
  intro A hA b m d hm hdb H hh
  have hm' : 0 < (m:ℝ) := by positivity
  have hmn : (m:ℝ) ≤ (↑(m+d):ℝ) := by exact_mod_cast Nat.le_add_right m d
  calc
    H ≤ scale m d ^ m * ((↑(m+d) : ℝ) / m)^m *
        (A * m * (m.factorial:ℝ)^2 / (↑(m+d):ℝ)^m) := by
      apply (mul_le_mul_iff_right₀ hm').mp
      refine hh.trans_eq ?_
      rw [perfect_factor hm,div_pow]
      field_simp
    _ ≤ Real.exp (4*b) * (A * (↑(m+d):ℝ) * (m.factorial:ℝ)^2 / (↑(m+d):ℝ)^m) := by
      refine mul_le_mul (losses hm hdb) ?_ (by positivity) (Real.exp_pos _).le
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn hA.le) (sq_nonneg _))
        (by positivity)
    _ = _ := by ring

end

end PerfectCovers.Holes
