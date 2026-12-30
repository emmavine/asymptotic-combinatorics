module

public import PositivePermanents.Mixture.Basic
public import PositivePermanents.Mixture.Deviation

@[expose] public section

/-! A Lipschitz bound and endpoint adjustments for the cubic profile. -/

namespace PositivePermanents.Mixture

open Finset ArrayPermanents
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {w : Weights d n} {ρ t : ℝ}

theorem exp_difference {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    Real.exp x - Real.exp y ≤ |x-y| := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel] at he
  have hh : (x-y)*Real.exp x ≤ |x-y| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos x).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr hx))
  linarith only [he,hh]

theorem exp_distance {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x-y| := by
  apply abs_le.mpr
  have hh := exp_difference hy x
  rw [abs_sub_comm] at hh
  exact ⟨by linarith,exp_difference hx y⟩

theorem curve_distance (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    |curve w t - curve w ρ| ≤ |t-ρ| := by
  unfold curve
  split
  · have hh := hw.density_nonneg
    have hu := hw.density_le_one hd hn
    have hn₁ : -(density w * t^2)/2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
    have hn₂ : -(density w * ρ^2)/2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
    refine (exp_distance hn₁ hn₂).trans ?_
    have he : |-(density w * t^2)/2 - -(density w * ρ^2)/2| =
        |t-ρ| * (density w*((t+ρ)/2)) := by
      rw [show -(density w * t^2)/2 - -(density w * ρ^2)/2 =
        -((t-ρ)*(density w*((t+ρ)/2))) by ring,abs_neg,abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ density w*((t+ρ)/2))]
    rw [he]
    exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ hu (by positivity) (by linarith))
  simp

theorem multiplier_distance (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    |multiplier (mix w ρ) - curve w ρ| ≤ 1/(2*n:ℝ) := by
  unfold multiplier curve
  split
  · have hu := (mix_valid hn hw hρ hr).density_nonneg
    have hv := hw.density_nonneg
    have hn₁ : -density (mix w ρ)/2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (by norm_num)
    have hn₂ : -(density w * ρ^2)/2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
    refine (exp_distance hn₁ hn₂).trans ?_
    rw [density_mix hd hn hw,
      show -(ρ^2*density w+(1-ρ^2)/n)/2 - -(density w*ρ^2)/2 = -((1-ρ^2)/(2*n)) by ring,
      abs_neg,abs_of_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hρ hr)) (by positivity))]
    exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)
  rw [sub_self,abs_zero]
  positivity

theorem curve_average {w : Weights 3 n} (hn : 0 < n) (hw : Polystochastic w)
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    |(∑ k ∈ range n, binomial n ρ k * curve w ((k:ℝ)/n)) - (1-ρ^n)*curve w ρ| ≤
      (1-ρ^n)/Real.sqrt n := by
  rw [← binomial_partial n ρ,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [binomial_partial]
  refine le_trans (sum_le_sum ?_) (absolute_moment hn hρ hr)
  intro k hk
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast (mem_range.mp hk).le
  rw [← mul_sub,abs_mul,abs_of_nonneg (binomial_nonneg hρ hr _ _)]
  exact mul_le_mul_of_nonneg_left (curve_distance (by decide) hn hw (by positivity)
    ((div_le_one (by positivity)).mpr hk') hρ hr) (binomial_nonneg hρ hr _ _)

theorem shift_first (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    |(1-ρ^n)*curve w ρ - (1-ρ^n)*multiplier (mix w ρ)| ≤ (1-ρ^n)/Real.sqrt n := by
  have hh := sub_nonneg.mpr (pow_le_one₀ hρ hr (n:=n))
  rw [← mul_sub,abs_mul,abs_of_nonneg hh,abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left (multiplier_distance hd hn hw hρ hr) hh).trans ?_
  rw [← mul_div_assoc,mul_one]
  exact (div_le_div_of_nonneg_left hh (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n] :
    (n:ℝ) ≤ 2*n)).trans (sqrt_bound hn hρ hr)

theorem shift_second (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    |(1-ρ^n)*curve w ρ - (curve w ρ - ρ^n*multiplier w)| ≤ (1-ρ^n)/Real.sqrt n := by
  rw [show (1-ρ^n)*curve w ρ - (curve w ρ - ρ^n*multiplier w) =
    ρ^n*(curve w 1-curve w ρ) by rw [curve_one]; ring,
    abs_mul,abs_of_nonneg (pow_nonneg hρ n)]
  have he := curve_distance hd hn hw (by norm_num : (0:ℝ) ≤ 1) le_rfl hρ hr
  rw [abs_of_nonneg (sub_nonneg.mpr hr)] at he
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg hρ _)).trans
    ((endpoint_bound hn hρ hr).trans (sqrt_bound hn hρ hr))

end

end PositivePermanents.Mixture
