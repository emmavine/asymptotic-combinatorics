module

public import PerfectCovers.Rigidity.Statement

@[expose] public section

/-! Moment bounds for sums of real parts of finite abelian characters. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

def gap (χ : AddChar G ℂ) (h : G) : ℝ := 1 - (χ h).re

theorem gap_nonneg (χ : AddChar G ℂ) (h : G) : 0 ≤ gap χ h :=
  sub_nonneg.mpr (le_trans (Complex.re_le_norm _) (χ.norm_apply h).le)

theorem char_conj (χ : AddChar G ℂ) (h : G) : conj (χ h) = χ (-h) := by
  rw [χ.map_neg_eq_inv,← AddChar.inv_apply_eq_conj]

theorem char_orthogonal (h k : G) : ∑ χ : AddChar G ℂ, χ h * conj (χ k) =
    if h = k then (Fintype.card G:ℂ) else 0 := by
  simp only [char_conj,← AddChar.map_add_eq_mul,← sub_eq_add_neg,AddChar.sum_apply_eq_ite,
    sub_eq_zero]

def series (w : G → ℝ) (χ : AddChar G ℂ) : ℂ := ∑ h, (w h:ℂ)*χ h

theorem series_centered (w : G → ℝ) (hw : w 0 = 0) :
    ∑ χ : AddChar G ℂ, (series w χ).re = 0 := by
  rw [← Complex.re_sum]
  unfold series
  rw [sum_comm]
  simp [← mul_sum,AddChar.sum_apply_eq_ite,hw]

theorem series_projection (w : G → ℝ) (k : G) :
    ∑ χ : AddChar G ℂ, series w χ * conj (χ k) = (w k:ℂ)*Fintype.card G := by
  unfold series
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp [← mul_sum,char_orthogonal]

theorem series_norm (w : G → ℝ) :
    ∑ χ : AddChar G ℂ, ‖series w χ‖^2 = (Fintype.card G:ℝ) * ∑ h, w h ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj',
    Complex.ofReal_natCast]
  have h (χ : AddChar G ℂ) :
      series w χ * conj (series w χ) = ∑ k, (w k:ℂ)*(series w χ * conj (χ k)) := by
    conv_lhs => rhs; rw [series,map_sum]
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul,Complex.conj_ofReal]
    ring
  simp only [h]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum,series_projection]
  ring

theorem series_second (w : G → ℝ) :
    ∑ χ : AddChar G ℂ, (series w χ).re^2 ≤ (Fintype.card G:ℝ) * ∑ h, w h ^ 2 := by
  rw [← series_norm]
  refine sum_le_sum fun χ _ => ?_
  linarith [Complex.sq_norm_sub_sq_re (series w χ),sq_nonneg (series w χ).im]

end

end PerfectCovers.Rigidity
