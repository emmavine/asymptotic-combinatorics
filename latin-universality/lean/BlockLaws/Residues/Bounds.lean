module

public import BlockLaws.Residues.Scalar

@[expose] public section

/-!
# Uniform estimates for the scalar parameters

Powers in the error terms are powers of the common scale parameter.
The constants are independent of the order, the square and the modulus.
-/

namespace BlockLaws.Residues

open Real

noncomputable section

variable {n l : ℕ} {x η C c v : ℝ}

theorem scaled_exp (m : ℕ) (hm : 0 < m) (hc : 0 < c) (hx : 0 < x) :
    exp (-(c*x^14)) ≤ ((m:ℝ)/c)^m / x^(14*m) := by
  let y := c*x^14 / (m:ℝ)
  have hy : 0 < y := by unfold y; positivity
  have he : y ≤ exp y := by linarith [add_one_le_exp y]
  have hp := pow_le_pow_left₀ hy.le he m
  rw [← exp_nat_mul,show (m:ℝ)*y = c*x^14 by unfold y; field_simp] at hp
  rw [exp_neg,← one_div]
  refine (one_div_le_one_div_of_le (pow_pos hy m) hp).trans_eq ?_
  unfold y
  rw [pow_mul,← one_pow m,← div_pow,← div_pow]
  congr 1
  field_simp

theorem broader_bound (hx : 1 ≤ x) : broader (x^7) ≤ 128 / x^21 := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  rw [broader,show -(x^7)^2 / 4 = -(1/4*x^14) by ring]
  refine (mul_le_mul_of_nonneg_left (scaled_exp 2 (by decide)
    (show (0:ℝ) < 1/4 by norm_num) hx') (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc]
  norm_num
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ hx (by decide))

theorem order_tail (hn : 0 < n) (hC : 0 < C) (hc : 0 < c) :
    n * (C * exp (-(c*scale n^14))) ≤ C * (14/c)^14 / scale n^21 := by
  have hx := scale_pos hn
  have he := scaled_exp 14 (by decide) hc hx
  norm_num at he
  calc
    _ ≤ (n:ℝ) * (C * ((14/c)^14 / scale n^196)) := by gcongr
    _ = C * (14/c)^14 / scale n^36 := by
      conv_lhs => lhs; rw [← scale_full n]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (scale_ge hn) (by decide))

theorem correction_bound (hn : 2 ≤ n) :
    1 ≤ correction n ∧ 2 * (correction n - 1) ≤ 16 / scale n^21 := by
  have hn' : 0 < n := by omega
  have hx := scale_pos hn'
  have ht : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n - 1 := by linarith
  constructor
  · exact one_le_pow₀ ((one_le_div hp).mpr (by linarith))
  · calc
      _ ≤ 16 / (n:ℝ) := by
        unfold correction
        field_simp
        nlinarith [sq_nonneg ((n:ℝ)-2)]
      _ ≤ _ := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        exact (pow_le_pow_right₀ (scale_ge hn') (by decide : 21 ≤ 160)).trans_eq (scale_full n)

theorem shift_bound (hn : 0 < n) (hη : 0 < η) (hv : η^6 ≤ v) :
    π / width n v ≤ (1/η^6) / scale n^21 := by
  have hp := lt_of_lt_of_le (by positivity : 0 < η^6) hv
  have hx := scale_pos hn
  have hm := (pow_le_pow_right₀ (scale_ge hn) (by decide : 21 ≤ 160)).trans_eq (scale_full n)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnn : scale n^21 ≤ (n:ℝ)^2 := hm.trans (by nlinarith)
  calc
    _ = 1 / (2 * v * (n:ℝ)^2) := by unfold width; field_simp
    _ ≤ 1 / (η^6 * scale n^21) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul (hv.trans (by linarith : v ≤ 2*v)) hnn (by positivity) (by positivity)
    _ = _ := by ring

/-- One coefficient for all errors inherited from the local estimate. -/
def budget (η C c : ℝ) := C + 128 + 16 + 1/η^6 + C * (14/c)^14

theorem budget_pos (hη : 0 < η) (hC : 0 < C) (hc : 0 < c) : 0 < budget η C c := by
  unfold budget
  positivity

theorem error_bounds (hn : 2 ≤ n) (hη : 0 < η) (hv : η^6 ≤ v) (hC : 0 < C) (hc : 0 < c) :
    C / scale n^21 + broader (scale n^7) + 2 * (correction n - 1) ≤
        budget η C c / scale n^21 ∧
    π / width n v + C / scale n^21 + broader (scale n^7) ≤ budget η C c / scale n^21 ∧
    n * (C * exp (-(c*scale n^14))) ≤ budget η C c / scale n^21 := by
  have hn' : 0 < n := by omega
  have hx := scale_pos hn'
  have hb := broader_bound (scale_ge hn')
  have hr := (correction_bound hn).2
  have hs := shift_bound hn' hη hv
  have ht := order_tail hn' hC hc
  unfold budget
  simp only [add_div]
  exact ⟨by linarith [show 0 ≤ (1/η^6) / scale n^21 by positivity,
      show 0 ≤ C * (14/c)^14 / scale n^21 by positivity],
    by linarith [show 0 ≤ 16 / scale n^21 by positivity,
      show 0 ≤ C * (14/c)^14 / scale n^21 by positivity],
    ht.trans (le_add_of_nonneg_left (by positivity))⟩

/-- Coefficient for the Fourier terms other than the constant. -/
def oscillation (η : ℝ) := inverseSquares / (π^2 * η^6)

theorem oscillation_nn (η : ℝ) : 0 ≤ oscillation η :=
  div_nonneg squares_nn (by positivity)

theorem fourier_bound (hn : 0 < n) (hl : 2 ≤ l) (hη : 0 < η) (hv : η^6 ≤ v)
    {A : ℝ} (ha : width n v / (l:ℝ)^2 / 2 ≤ A) :
    (π*A)⁻¹ * inverseSquares ≤ oscillation η * ((l:ℝ)/n)^2 := by
  have hp := lt_of_lt_of_le (by positivity : 0 < η^6) hv
  have hw : 0 < width n v := by unfold width; positivity
  calc
    _ ≤ (π*(width n v / (l:ℝ)^2 / 2))⁻¹ * inverseSquares := by
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ha pi_pos.le)) squares_nn
    _ = inverseSquares / (π^2 * v) * ((l:ℝ)/n)^2 := by unfold width; field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left squares_nn (by positivity) (by gcongr)) (sq_nonneg _)

theorem peak_bound (hn : 0 < n) (hl : 2 ≤ l) (hv : v ≤ 1) :
    exp (-(2 * π^2 / ((l:ℝ)/n)^2)) ≤ exp (-(π*(width n v/(l:ℝ)^2))) := by
  rw [exp_le_exp,neg_le_neg_iff,width]
  calc
    _ ≤ π * (2 * π * 1 * (n:ℝ)^2 / (l:ℝ)^2) := by gcongr
    _ = _ := by field_simp

end
end BlockLaws.Residues
