module

public import BlockLaws.Residues.Statement
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Elementary estimates for the periodic Gaussian

The auxiliary inverse-square series uses the convention that the term
at zero is zero. Its precise value is not needed.
-/

namespace BlockLaws.Residues

open Finset Real

noncomputable section

def weight (A : ℝ) (j : ℤ) := exp (-π * A * (j:ℝ)^2)

def theta (A z : ℝ) := ∑' j : ℤ, weight A j * cos (2 * π * z * j)

def inverseSquares : ℝ := ∑' j : ℤ, 1 / (j:ℝ)^2

variable {A B : ℝ}

theorem square_series : Summable (fun j : ℤ => 1 / (j:ℝ)^2) :=
  summable_one_div_int_pow.mpr (by decide)

theorem squares_nn : 0 ≤ inverseSquares := tsum_nonneg fun _ => by positivity

theorem weight_pos (A : ℝ) (j : ℤ) : 0 < weight A j := exp_pos _

theorem weight_bound (ha : 0 < A) {j : ℤ} (hj : j ≠ 0) :
    weight A j ≤ (π*A)⁻¹ * (1 / (j:ℝ)^2) := by
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have he : π * A * (j:ℝ)^2 ≤ exp (π * A * (j:ℝ)^2) :=
    by linarith [add_one_le_exp (π * A * (j:ℝ)^2)]
  rw [weight,neg_mul,neg_mul,exp_neg]
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by positivity) he).trans_eq (by ring)

theorem delta_series : Summable (fun j : ℤ => if j = 0 then (1:ℝ) else 0) := by
  exact summable_of_ne_finset_zero (s := {0}) fun j hj => by simpa using hj

theorem weight_summable (ha : 0 < A) : Summable (weight A) := by
  refine Summable.of_nonneg_of_le (fun j => (weight_pos _ _).le) ?_
    (delta_series.add (square_series.mul_left (π*A)⁻¹))
  intro j
  by_cases hj : j = 0
  · simp [hj,weight]
  · simpa only [Pi.add_apply,if_neg hj,zero_add] using weight_bound ha hj

theorem term_abs (A z : ℝ) (j : ℤ) :
    |weight A j * cos (2 * π * z * j)| ≤ weight A j := by
  rw [abs_mul,abs_of_pos (weight_pos _ _)]
  exact mul_le_of_le_one_right (weight_pos _ _).le (abs_cos_le_one _)

theorem theta_summable (ha : 0 < A) (z : ℝ) :
    Summable (fun j : ℤ => weight A j * cos (2 * π * z * j)) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => by rw [Real.norm_eq_abs]; exact term_abs A z j) (weight_summable ha)

theorem theta_zero (A : ℝ) : theta A 0 = ∑' j, weight A j := by simp [theta]

theorem theta_zero_nn (A : ℝ) : 0 ≤ theta A 0 := by
  rw [theta_zero]
  exact tsum_nonneg (fun _ => (weight_pos _ _).le)

theorem theta_peak (ha : 0 < A) (z : ℝ) : theta A z ≤ theta A 0 := by
  rw [theta_zero]
  exact (theta_summable ha z).tsum_le_tsum (fun j =>
    (le_abs_self _).trans (term_abs A z j)) (weight_summable ha)

theorem peak_lower (ha : 0 < A) : 1 + exp (-(π*A)) ≤ theta A 0 := by
  rw [theta_zero]
  have he := (weight_summable ha).sum_le_tsum ({0,1} : Finset ℤ)
    (fun j _ => (weight_pos _ _).le)
  simpa [weight] using he

theorem peak_antitone (ha : 0 < A) (hb : A ≤ B) : theta B 0 ≤ theta A 0 := by
  rw [theta_zero,theta_zero]
  refine (weight_summable (ha.trans_le hb)).tsum_le_tsum ?_ (weight_summable ha)
  intro j
  rw [weight, weight,neg_mul,neg_mul,neg_mul,neg_mul,exp_le_exp,neg_le_neg_iff]
  gcongr

theorem tsum_abs_le {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g)
    (he : ∀ j, |f j| ≤ g j) : |∑' j, f j| ≤ ∑' j, g j := by
  rw [abs_le]
  constructor
  · rw [neg_le, ← tsum_neg]
    exact hf.neg.tsum_le_tsum (fun j => (neg_le_abs _).trans (he j)) hg
  · exact hf.tsum_le_tsum (fun j => (le_abs_self _).trans (he j)) hg

theorem theta_error (ha : 0 < A) (z : ℝ) :
    |theta A z - 1| ≤ (π*A)⁻¹ * inverseSquares := by
  have he : (∑' j : ℤ, if j = 0 then (1:ℝ) else 0) = 1 := by simp
  unfold theta
  rw [← he,← (theta_summable ha z).tsum_sub delta_series,inverseSquares,← tsum_mul_left]
  refine tsum_abs_le ((theta_summable ha z).sub delta_series)
    (square_series.mul_left (π*A)⁻¹) ?_
  intro j
  by_cases hj : j = 0
  · simp [hj,weight]
  · simp only [Pi.sub_apply,if_neg hj,sub_zero]
    exact (term_abs A z j).trans (weight_bound ha hj)

theorem peak_upper (ha : 0 < A) :
    theta A 0 ≤ 1 + (π*A)⁻¹ * inverseSquares := by
  linarith [(abs_le.mp (theta_error ha 0)).2]

end
end BlockLaws.Residues
