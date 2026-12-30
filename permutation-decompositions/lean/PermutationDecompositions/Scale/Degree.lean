module

public import PermutationDecompositions.Scale.Logarithm

@[expose] public section

/-! Powers of the degree absorb losses in the local and pair bounds. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Decomp Filter

namespace Scale

variable {a η : ℝ} {w d P : ℕ}

theorem size_product (hd : 0 < (d:ℝ)) :
    (d:ℝ)^η * (d:ℝ)^(1-η) = d := by
  rw [← Real.rpow_add hd,show η+(1-η) = 1 by ring,Real.rpow_one]

theorem ratio (ha : 0 < a) (hη : η ≤ 1) (he : η = 32*a)
    (hw : 1 ≤ w) (hwd : w ≤ d^8) (h : 3402 ≤ (w:ℝ)^a) :
    3402 ≤ (d:ℝ)^η ∧ 2 / (d:ℝ) ≤ (w:ℝ)^(-a) := by
  have hw1 : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have hd1 : (1:ℝ) ≤ d := by
    exact_mod_cast (show 1 ≤ d from Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hwd; omega))
  have hd : 0 < (d:ℝ) := by linarith
  have hh := transfer ha he hwd
  refine ⟨h.trans ((Real.rpow_le_rpow_of_exponent_le hw1 (by linarith : a ≤ 4*a)).trans hh),?_⟩
  have hx : (d:ℝ)^η ≤ d := (Real.rpow_le_rpow_of_exponent_le hd1 hη).trans_eq (Real.rpow_one _)
  rw [Real.rpow_neg (by positivity),← one_div,div_le_div_iff₀ hd (by positivity),one_mul]
  calc
    _ ≤ (w:ℝ)^a * (w:ℝ)^a := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (w:ℝ)^(a+a) := (Real.rpow_add (by linarith : 0 < (w:ℝ)) _ _).symm
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hw1 (by linarith : a+a ≤ 4*a)).trans (hh.trans hx)

theorem local_estimate (ha : 0 < a) (he : η = 32*a) (hw : 1 ≤ w) (hwd : w ≤ d^8)
    {E : ℕ} (h : 4 * (P:ℝ) * Real.log (2 * (w:ℝ)^E) ≤ (w:ℝ)^(2*a) * Real.log 2) :
    4 * (P * (d:ℝ)^(1-η)) * Real.log (2 * (w:ℝ)^E) ≤
      ((w:ℝ)^(-a))^2 * d * Real.log 2 := by
  have hw0 : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w from hw)
  have hd : 0 < (d:ℝ) := by
    exact_mod_cast (show 0 < d from Nat.pos_of_ne_zero (by rintro rfl; simp at hwd; omega))
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hz : ((w:ℝ)^(-a))^2 = ((w:ℝ)^(2*a))⁻¹ := by
    rw [Real.rpow_neg hw0.le, inv_pow, two_mul, Real.rpow_add hw0, sq]
  rw [hz,mul_assoc _ (d:ℝ),inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have ht := transfer ha he hwd
  rw [show 4*a = 2*a+2*a by ring,Real.rpow_add hw0] at ht
  have h1 := mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (d:ℝ)^(1-η)*(w:ℝ)^(2*a))
  have h2 := mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ (d:ℝ)^(1-η)*Real.log 2)
  have h3 := congrArg (fun z : ℝ => z * Real.log 2) (size_product (η := η) hd)
  linarith only [h1,h2,h3]

end Scale

end

end PermutationDecompositions
