module

public import PlexMaximum.Rare.Weighted.Basic
public import NearTransversals.Sequential
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Exact finite summation over independent integer priorities. -/

namespace PlexMaximum.Rare.Weighted

open Finset Function
open NearTransversals.Reveal (sum_update)
open scoped Classical

noncomputable section

variable {m : ℕ} {i j k : Fin m}

/-- Resample one coordinate. The extra coordinate is exchanged with its old value. -/
theorem resample (hm : 0 < m) (i : Fin m) {F H : Priorities m → ℝ}
    (h : ∀ q : Priorities m, ∑ t, F (update q i t) = ∑ t, H (update q i t)) :
    ∑ q, F q = ∑ q, H q := by
  apply mul_left_cancel₀ (show (Fintype.card (Fin m) : ℝ) ≠ 0 by
    rw [Fintype.card_fin]; positivity)
  rw [← sum_update i F,← sum_update i H]
  exact sum_congr rfl fun q _ => h q

def gate (u t : Fin m) : ℝ := if u ≤ t then 1 else 0

theorem gate_nonneg (u t : Fin m) : 0 ≤ gate u t := by
  unfold gate
  split <;> norm_num

theorem gate_le (u t : Fin m) : gate u t ≤ 1 := by
  unfold gate
  split <;> norm_num

theorem gate_total (hm : 0 < m) (t : Fin m) :
    ∑ u, gate u t = (m:ℝ) * rate t := by
  have he : (univ.filter fun u : Fin m => u ≤ t) = Iic t := by ext; simp
  simp only [gate,← sum_filter,he,sum_const,nsmul_eq_mul,Fin.card_Iic,rate]
  push_cast
  field_simp

theorem gate_average (hm : 0 < m) (hji : j ≠ i) (F : Priorities m → ℝ)
    (hf : ∀ q v, F (update q j v) = F q) :
    (∑ q : Priorities m, gate (q j) (q i) * F q) =
      ∑ q : Priorities m, rate (q i) * F q := by
  apply resample hm j
  intro q
  simp only [update_self,update_of_ne (Ne.symm hji),hf]
  rw [← sum_mul,gate_total hm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

/-- Two distinct owners, neither equal to the current row, each contribute one rate. -/
theorem two_gate_average (hm : 0 < m) (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (F : Fin m → ℝ) :
    (∑ q : Priorities m, gate (q j) (q i) * (gate (q k) (q i) * F (q i))) =
      ∑ q : Priorities m, (rate (q i))^2 * F (q i) := by
  have hj := gate_average hm hji (fun q => gate (q k) (q i) * F (q i))
    (fun q v => by simp only [update_of_ne (Ne.symm hjk),update_of_ne (Ne.symm hji)])
  have hk := gate_average hm hki (fun q => rate (q i) * F (q i))
    (fun q v => by simp only [update_of_ne (Ne.symm hki)])
  calc
    _ = _ := hj
    _ = ∑ q : Priorities m, gate (q k) (q i) * (rate (q i) * F (q i)) :=
      sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := hk
    _ = _ := sum_congr rfl fun _ _ => by rw [sq,mul_assoc]

theorem log_budget (m : ℕ) :
    Real.log (budget m) = ∑ t : Fin m, Real.log (allowance t) := by
  rw [budget_eq,Real.log_prod (fun t _ => (allowance_pos t).ne')]

theorem log_average (hm : 0 < m) (i : Fin m) :
    (∑ q : Priorities m, Real.log (allowance (q i))) =
      ∑ _q : Priorities m, Real.log (budget m) / m := by
  apply resample hm i
  intro q
  simp only [update_self]
  rw [← log_budget,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem log_total (hm : 0 < m) :
    (∑ q : Priorities m, ∑ i, Real.log (allowance (q i))) =
      ∑ _q : Priorities m, Real.log (budget m) := by
  rw [sum_comm]
  simp only [log_average hm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end

end PlexMaximum.Rare.Weighted
