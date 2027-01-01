module

public import SpectralFactors.Scale.Sizes

@[expose] public section

/-! One variance test for the full range of local and global sums. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real Budget

namespace Scale

variable {R d i j : ℕ} {a c N : ℝ}

namespace Large

variable (z : Large R d)
include z

lemma main_cost {F : ℝ} (hf : 0 ≤ F) (hn : (R:ℝ)^300*F ≤ N) :
    16*time d*weight R^2*F ≤ tolerance R^2*N := by
  have hr := z.pos
  have hc : 16*time d*weight R^2 ≤ tolerance R^2*(R:ℝ)^300 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left z.clock (by norm_num : (0:ℝ) ≤ 16)) (sq_nonneg _)) ?_
    unfold weight tolerance tiny
    rw [div_pow,one_pow,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    convert z.scale (c:=16) (i:=269) (j:=300) (by norm_num) (by decide) using 1
    ring
  exact (mul_le_mul_of_nonneg_right hc hf).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn (sq_nonneg _))

lemma support_cost {F : ℝ} (hf : F ≤ (d:ℝ)^3) :
    64*weight R^2*F ≤ tolerance R^2*base d^10 := by
  have hr := z.pos
  have hc : 64*weight R^2 ≤ tolerance R^2*d := by
    unfold weight tolerance tiny
    rw [div_pow,one_pow,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    convert z.fit (c:=64) (i:=268) (by norm_num) (by decide) using 1
    ring
  refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 64*weight R^2)).trans
    ((mul_le_mul_of_nonneg_right hc (by positivity )).trans ?_)
  rw [mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) (le_base d) _).trans
      (pow_le_pow_right₀ (base_one d) (by decide))) (sq_nonneg _)

lemma cost {F : ℝ} (hf : 0 ≤ F) (hn : (R:ℝ)^300*F ≤ N) (hs : F ≤ (d:ℝ)^3) :
    8*Spread.clock d N*weight R^2*F*N ≤ (tolerance R*N)^2 :=
  Spread.split_clock ((by positivity : 0 ≤ (R:ℝ)^300*F).trans hn) (z.tiny_pos 130).le
    (z.main_cost hf hn) (z.support_cost hs)

lemma local_cost {F : ℝ} (hf : 0 ≤ F) (hn : (R:ℝ)^300*F ≤ N) :
    8*time d*weight R^2*F*N ≤ (tolerance R*N)^2 := by
  have hh : 0 ≤ N := (by positivity : 0 ≤ (R:ℝ)^300*F).trans hn
  have hp := mul_le_mul_of_nonneg_right (z.main_cost hf hn) hh
  linarith only [hp, sq_nonneg (tolerance R*N)]

end Large

end Scale

end

end SpectralFactors
