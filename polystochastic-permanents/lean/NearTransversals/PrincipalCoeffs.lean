module

public import NearTransversals.ChoiceLoss
public import NearTransversals.PrincipalRecurrence
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Signed coefficients and their positive majorants. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

variable {L : Type*} [Fintype L] [DecidableEq L]

def observed (F : ℂ → ℂ) (μ : Finset L → ℝ) (k j : ℕ) :=
  (k.choose j:ℂ) * probeSum F μ j

def coeff (μ : Finset L → ℝ) (k j : ℕ) := observed id μ k j

def majorant (μ : Finset L → ℝ) (k j : ℕ) :=
  (k.choose j:ℝ) * ∑ A : RowList L j, draw μ A * ‖principalValue A‖

def restricted (F : ℂ → ℂ) (μ q : Finset L → ℝ) (k j : ℕ) (r : ℝ) :=
  (k.choose j:ℂ) * (r:ℂ) * componentSum F μ q j

def restrictedAbs (μ q : Finset L → ℝ) (k j : ℕ) (r : ℝ) :=
  (k.choose j:ℝ) * ∑ A : RowList L j, draw μ A * ‖principalValue A‖ * (r*fresh q A)

theorem majorant_cast (μ : Finset L → ℝ) (k j : ℕ) :
    (majorant μ k j:ℂ) = observed (fun z => (‖z‖:ℂ)) μ k j := by
  simp only [majorant,observed,probeSum,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem restrictedAbs_cast (μ q : Finset L → ℝ) (k j : ℕ) (r : ℝ) :
    (restrictedAbs μ q k j r:ℂ) = restricted (fun z => (‖z‖:ℂ)) μ q k j r := by
  simp only [restrictedAbs,restricted,componentSum,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_natCast,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {n k j d : ℕ} {a b v r K : ℝ} {μ q : Finset L → ℝ}

theorem SupportLaw.majorant_nonneg (h : SupportLaw n a b μ) (k j : ℕ) :
    0 ≤ majorant μ k j := mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun A _ => mul_nonneg (h.draw_nonneg A) (norm_nonneg _))

theorem SupportLaw.coeff_le (h : SupportLaw n a b μ) (k j : ℕ) :
    ‖coeff μ k j‖ ≤ majorant μ k j := by
  rw [coeff,observed,norm_mul,Complex.norm_natCast,majorant]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun A _ => ?_))
    (Nat.cast_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.draw_nonneg _)]
  exact le_rfl

theorem SupportLaw.restricted_le (h : SupportLaw n a b μ) (c : ChoiceScale n d j r K)
    (hq : Controlled n d v q) (k : ℕ) : restrictedAbs μ q k j r ≤ 6 * majorant μ k j := by
  rw [restrictedAbs,majorant,mul_left_comm (6:ℝ),mul_sum _ _ (6:ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun A _ => ?_) (Nat.cast_nonneg _)
  rw [mul_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_left ((c.fresh_le hq A).trans ((c.main_le hq).trans hq.hi))
    (mul_nonneg (h.draw_nonneg A) (norm_nonneg _))

theorem restricted_identity (μ q : Finset L → ℝ) (k j : ℕ) (r y : ℝ) :
    restricted id μ q k j r - (y:ℂ) * coeff μ k j =
      (k.choose j:ℂ) * ∑ A : RowList L j, (draw μ A:ℂ) * principalValue A *
        ((r * fresh q A - y : ℝ):ℂ) := by
  simp only [restricted,coeff,observed,componentSum,probeSum,Complex.ofReal_sub,Complex.ofReal_mul,
    id_eq,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem SupportLaw.restricted_error (h : SupportLaw n a b μ) (c : ChoiceScale n d j r K)
    (hq : Controlled n d v q) (k : ℕ) :
    ‖restricted id μ q k j r - ((K*(v/(n:ℝ)^d):ℝ):ℂ) * coeff μ k j‖ ≤
      (342*(j+1:ℝ)/n) * majorant μ k j := by
  rw [restricted_identity,norm_mul,Complex.norm_natCast,majorant,
    mul_left_comm (342*_/_),mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun A _ => ?_))
    (Nat.cast_nonneg _)
  by_cases hp : PureRows A
  · rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (h.draw_nonneg _),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (c.fresh_le hq A)),mul_comm (342*_/ _)]
    exact mul_le_mul_of_nonneg_left (c.error hq hp) (mul_nonneg (h.draw_nonneg A) (norm_nonneg _))
  · simp [principalValue,hp]

end

end NearTransversals.Reveal
