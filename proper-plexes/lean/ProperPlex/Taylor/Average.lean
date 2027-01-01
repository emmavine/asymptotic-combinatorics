module

public import ProperPlex.Taylor.Scalar

@[expose] public section

namespace ProperPlex.Central
open Finset Complex

noncomputable section

open Stein
variable {m : ℕ} {p t : Fin m → ℝ} {a b c u v T : ℝ} {z : ℂ}

def centerChar (p t : Fin m → ℝ) : ℂ := ∑ i, (p i : ℂ) * Box.char (t i)

def cubicCell (p t : Fin m → ℝ) : ℝ := ∑ i, -(p i) / 6 * (t i)^3

def evenCell (p t : Fin m → ℝ) : ℝ := ∑ i, p i * evenPart (t i)

theorem evenCell_bounds (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ht : ∀ i, |t i| ≤ T) (hu : T ≤ 1) :
    1 - T^2 ≤ evenCell p t ∧ evenCell p t ≤ 1 := by
  constructor
  · have hh := sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (evenPart_bounds (ht i) hu).1 (hp i))
    rwa [← sum_mul,hs,one_mul] at hh
  · exact (sum_le_sum fun i _ =>
      mul_le_of_le_one_right (hp i) (evenPart_bounds (ht i) hu).2).trans_eq hs

theorem cubicCell_bound (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ht : ∀ i, |t i| ≤ T) : |cubicCell p t| ≤ T^3 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun i => p i * T^3) ?_).trans_eq
  · rw [← sum_mul,hs,one_mul]
  intro i _
  rw [abs_mul,abs_pow,abs_div,abs_neg,abs_of_nonneg (hp i),abs_of_pos (by norm_num : (0:ℝ) < 6)]
  exact mul_le_mul (div_le_self (hp i) (by norm_num))
    (pow_le_pow_left₀ (abs_nonneg _) (ht i) 3) (by positivity) (hp i)

theorem average_expansion (h0 : ∑ i, p i * t i = 0) :
    (evenCell p t : ℂ) + (cubicCell p t : ℂ) * I =
      ∑ i, (p i : ℂ) * ((evenPart (t i) : ℂ) + ((t i - t i^3/6 : ℝ) : ℂ) * I) := by
  calc
    _ = (evenCell p t : ℂ) + (((∑ i, p i * t i) + cubicCell p t : ℝ) : ℂ) * I := by
      rw [h0,zero_add]
    _ = _ := by
      unfold evenCell cubicCell
      rw [← sum_add_distrib,Complex.ofReal_sum,Complex.ofReal_sum,sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      ring

theorem centered_fourth (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (h0 : ∑ i, p i * t i = 0) (ht : ∀ i, |t i| ≤ T) (hu : T ≤ 1) :
    ‖centerChar p t - ((evenCell p t : ℂ) + (cubicCell p t : ℂ) * I)‖ ≤ T^5 := by
  rw [centerChar,average_expansion h0,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun i => p i * T^5) ?_).trans_eq
  · rw [← sum_mul,hs,one_mul]
  intro i _
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_left ((char_fourth ((ht i).trans hu)).trans
    (pow_le_pow_left₀ (abs_nonneg _) (ht i) 5)) (hp i)

end

end ProperPlex.Central
