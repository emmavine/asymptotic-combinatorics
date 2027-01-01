module

public import LatinPlexes.Data
public import NearTransversals.LatinEstimates

@[expose] public section

/-! Replacing the partial exponent by its limiting value. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)

namespace Partial

variable {N k : ℕ}

theorem exp_bound {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    |Real.exp b - Real.exp a| ≤ b-a := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab))]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
  rw [← Real.exp_add,sub_add_cancel] at h
  have hn := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hb) (sub_nonneg.mpr hab)
  linarith

theorem kappa_pos (T : Array3 N) : 0 ≤ kappa T :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem exponent_error {T : Array3 N} (hT : Polystochastic T) (hk : k < N) :
    |Real.exp (-(kappa T * (k:ℝ)^2) / (2 * (N:ℝ)^2)) - Real.exp (-kappa T / 2)| ≤
      ((N:ℝ)-k)/N := by
  have hn : 0 < N := by omega
  have hle : (k:ℝ) ≤ N := by exact_mod_cast hk.le
  have hk0 := kappa_pos T
  have hs : (k:ℝ)^2 ≤ (N:ℝ)^2 := by gcongr
  have hab : -kappa T / 2 ≤ -(kappa T * (k:ℝ)^2) / (2 * (N:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hs hk0]
  have hb : -(kappa T * (k:ℝ)^2) / (2 * (N:ℝ)^2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  refine (exp_bound hab hb).trans ?_
  have hκ := mul_le_mul_of_nonneg_right (hT.kappa_le_one hn) (sub_nonneg.mpr hs)
  field_simp
  nlinarith [sq_nonneg ((N:ℝ)-k)]

theorem error {T : Array3 N} (hT : Polystochastic T) (hk : k < N) {C : ℝ} (hc : 0 < C)
    (hw : NearTransversals.RelativeEstimate C N (permanent T k) (NearTransversals.weightedMain T k)) :
    |permanent T k / latinFactor N k - Real.exp (-kappa T/2)| ≤
      C / Real.sqrt N + ((N:ℝ)-k)/N := by
  let a := Real.exp (-(kappa T * (k:ℝ)^2) / (2 * (N:ℝ)^2))
  have hf := NearTransversals.latinFactor_pos hk
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (kappa_pos T) (sq_nonneg _))) (by positivity))
  change |permanent T k - latinFactor N k * a| ≤ C / Real.sqrt N * (latinFactor N k * a) at hw
  refine (abs_sub_le _ a _).trans (add_le_add ?_ (exponent_error hT hk))
  rw [div_sub' hf.ne',abs_div,abs_of_pos hf,div_le_iff₀ hf]
  rw [← mul_assoc] at hw
  exact hw.trans (mul_le_of_le_one_right (by positivity) ha)

end Partial

end

end LatinPlexes
