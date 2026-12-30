module

public import LatinPlexes.Mean.Product

@[expose] public section

/-! Testing the mean at the origin and at both signs of a parameter. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot Tensor Fibres

namespace Mean

variable {n r k : ℕ} {L : Square n} {D : Finset (Entry (r*n))}

theorem average_error {ι : Type*} [Fintype ι] (hc : 0 < (Fintype.card ι : ℝ))
    {f : ι → ℝ} {a x δ : ℝ} (hs : ∑ i, f i = (Fintype.card ι : ℝ) * a)
    (h : ∀ i, |f i - x| ≤ δ) : |a - x| ≤ δ := by
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = |(Fintype.card ι : ℝ) * (a-x)| := by rw [abs_mul,abs_of_pos hc]
    _ = |∑ i, (f i - x)| := by rw [sum_sub_distrib,hs,sum_const,card_univ,nsmul_eq_mul,mul_sub]
    _ ≤ ∑ i, |f i - x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, δ := sum_le_sum (fun i _ => h i)
    _ = _ := by simp

theorem estimate (hn : 1 ≤ n) (hr : 1 ≤ r) (hL : IsLatin L)
    {b δ t : ℝ} (htest : Test L r k b δ) (ht : |t| < radius r) :
    |normal L r k b t - Real.exp (beta r - alpha r * t^2)| ≤ δ := by
  refine average_error (choices_pos n hr) (identity hr L k b t) (fun A => ?_)
  have h := htest _ (stochastic hL ht A) (supported L ht A)
  rw [exponent hn hr] at h
  exact h

theorem normal_zero (L : Square n) (r k : ℕ) (b : ℝ) :
    normal L r k b 0 = (lifted L r k).card / (b * volume n r k) := by
  simp [normal]

theorem mass (hn : 1 ≤ n) (hr : 1 ≤ r) (hL : IsLatin L)
    {b δ : ℝ} (htest : Test L r k b δ) (hd : δ ≤ 1) :
    (lifted L r k).card / (b * volume n r k) ≤ 2 := by
  have ha := estimate hn hr hL htest (t:=0) (by simpa using radius_pos hr)
  have he : Real.exp (beta r) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  rw [normal_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at ha
  linarith [(abs_le.mp ha).2]

end Mean

end

end LatinPlexes
