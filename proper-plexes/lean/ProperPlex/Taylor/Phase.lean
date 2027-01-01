module

public import ProperPlex.Taylor.Average

@[expose] public section

namespace ProperPlex.Central
open Finset Complex

noncomputable section

open Stein
variable {m : ℕ} {p t : Fin m → ℝ} {a b c u v T : ℝ} {z : ℂ}

theorem phase_error (ht : 0 ≤ T) (hu : T ≤ 1) (ha : 1 - T^2 ≤ a) (hv : a ≤ 1)
    (hc : |c| ≤ T^3) (hz : ‖z - ((a : ℂ) + c * I)‖ ≤ T^5) :
    ‖z - a * Box.char c‖ ≤ 3 * T^5 := by
  have ha₀ : 0 ≤ a := by linarith only [ha,pow_le_one₀ ht hu (n := 2)]
  have he : ‖(a : ℂ) * (Box.char c - 1 - c * I)‖ ≤ T^5 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha₀]
    apply (mul_le_of_le_one_left (norm_nonneg _) hv).trans
    apply (char_residual (hc.trans (pow_le_one₀ ht hu))).trans
    apply (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ht hu (by decide)
  have hf : ‖((1-a : ℝ) : ℂ) * c * I‖ ≤ T^5 := by
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      Complex.norm_I,mul_one,abs_of_nonneg (sub_nonneg.mpr hv)]
    exact (mul_le_mul (by linarith only [ha] : 1-a ≤ T^2) hc (abs_nonneg _) (sq_nonneg _)).trans_eq
      (by ring)
  rw [show z - a * Box.char c =
    (z - ((a : ℂ) + c * I)) + ((1-a : ℝ) : ℂ) * c * I -
      (a : ℂ) * (Box.char c - 1 - c * I) by push_cast; ring]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hz hf)) he).trans_eq (by ring))

theorem replace_modulus (ht : 0 ≤ T) (hu : T ≤ 1/8) (ha : 1 - T^2 ≤ a)
    (hz : ‖z - a * Box.char c‖ ≤ 3 * T^5) :
    ‖z - (‖z‖ : ℂ) * Box.char c‖ ≤ ‖z‖ * (12 * T^5) := by
  have hx : T ≤ 1 := by linarith
  have ha₀ : 0 ≤ a := by linarith only [ha,pow_le_one₀ ht hx (n := 2)]
  have hh := (abs_norm_sub_norm_le z (a * Box.char c)).trans hz
  rw [norm_mul,Box.norm_char,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha₀] at hh
  have h₅ : T^5 ≤ T^2 := pow_le_pow_of_le_one ht hx (by decide)
  have h₂ : (1:ℝ)/2 ≤ ‖z‖ := by
    nlinarith only [ha,h₅,(abs_le.mp hh).1,pow_le_pow_left₀ ht hu 2]
  rw [show z - (‖z‖ : ℂ) * Box.char c = (z - a * Box.char c) +
    (a * Box.char c - (‖z‖ : ℂ) * Box.char c) by abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add hz (show ‖a * Box.char c - (‖z‖ : ℂ) * Box.char c‖ ≤ 3*T^5 from ?_)).trans
  · convert mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 12 * T^5) using 1
    ring
  · rw [← sub_mul,norm_mul,Box.norm_char,mul_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_sub_comm]
    exact hh

theorem character_error (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (h0 : ∑ i, p i * t i = 0) (ht : ∀ i, |t i| ≤ T) (hT : 0 ≤ T) (hu : T ≤ 1/8) :
    ‖centerChar p t - (‖centerChar p t‖ : ℂ) * Box.char (cubicCell p t)‖ ≤
      ‖centerChar p t‖ * (12 * T^5) := by
  have hx : T ≤ 1 := by linarith
  have he := evenCell_bounds hp hs ht hx
  exact replace_modulus hT hu he.1 (phase_error hT hx he.1 he.2
    (cubicCell_bound hp hs ht) (centered_fourth hp hs h0 ht hx))

end

end ProperPlex.Central
