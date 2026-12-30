module

public import PerfectCovers.Rigidity.Moments
public import PerfectCovers.Rigidity.Majorant

@[expose] public section

/-! Weighted orthogonality turns a pointwise exponential bound into an atom bound. -/

namespace PerfectCovers.Rigidity

open NearTransversals Finset
open scoped Classical

noncomputable section

open scoped ComplexConjugate

variable {n C : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
variable {L : Square n} {a b μ : Coord n → G} {E : Finset (Coord n)} {δ : ℝ}

structure Weights (U V : G → ℝ) : Prop where
  uneg : ∀ h, 0 ≤ U h
  vneg : ∀ h, 0 ≤ V h
  uZero : U 0 = 0
  vZero : V 0 = 0
  lower : 297/100 ≤ ∑ h, (U h + V h)
  upper : ∑ h, (U h + V h) ≤ 3
  localU : ∀ h, U h ≤ 3/100
  localAll : ∀ h, U h + V h ≤ 3/2

def weight (U V : G → ℝ) (h : G) : ℝ := (33/100)*U h + (1/2)*V h

def penalty (w : G → ℝ) (χ : AddChar G ℂ) : ℝ := ∑ h, w h * gap χ h

variable {U V : G → ℝ}

theorem Weights.nonneg (d : Weights U V) (h : G) : 0 ≤ weight U V h := by
  unfold weight
  have := d.uneg h
  have := d.vneg h
  positivity

theorem Weights.square (d : Weights U V) :
    ∑ h, weight U V h ^ 2 ≤ (∑ h, weight U V h)/100 + (3/8)*∑ h, V h := by
  rw [sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  have hi : weight U V h ≤ 3/4 := by
    unfold weight
    linarith [d.uneg h,d.localAll h]
  have hu : (33/100)*U h ≤ 1/100 := by linarith [d.localU h]
  calc
    _ = weight U V h*((33/100)*U h)+weight U V h*((1/2)*V h) := by
      rw [← mul_add, sq]; rfl
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left hu (d.nonneg h),
        mul_le_mul_of_nonneg_right hi (d.vneg h)]

theorem Weights.integrated (d : Weights U V) :
    majorant (∑ h, weight U V h) + (3/20)*∑ h, weight U V h ^ 2 ≤ 1/2 := by
  have hlo := d.lower
  have hhi := d.upper
  rw [sum_add_distrib] at hlo hhi
  have hu : 0 ≤ ∑ h, U h := sum_nonneg fun h _ => d.uneg h
  have hv : 0 ≤ ∑ h, V h := sum_nonneg fun h _ => d.vneg h
  apply second_moment_bound _ (∑ h, V h) _ (by linarith) hv _ _ d.square
  all_goals
    simp only [weight,sum_add_distrib,← mul_sum]
    linarith

theorem penalty_eq (w : G → ℝ) (χ : AddChar G ℂ) :
    penalty w χ = (∑ h, w h) - (series w χ).re := by
  simp [penalty,gap,series,mul_sub,sum_sub_distrib,Complex.re_sum]

theorem sum_majorant (w : G → ℝ) (hw : w 0 = 0) :
    ∑ χ : AddChar G ℂ, majorant (penalty w χ) ≤
      (Fintype.card G:ℝ) * (majorant (∑ h, w h) + (3/20)*∑ h, w h ^ 2) := by
  have he (χ : AddChar G ℂ) :
      majorant (penalty w χ) = majorant (∑ h, w h) -
        (3/10*(∑ h, w h)-11/16)*(series w χ).re + 3/20*(series w χ).re^2 := by
    rw [penalty_eq]
    unfold majorant
    ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,series_centered w hw,
    mul_zero,sub_zero,sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq]
  linarith only [series_second w]

theorem Weights.bound (d : Weights U V)
    (ht : ∀ χ, ‖term L a E χ‖ ≤ Real.exp (-penalty (weight U V) χ)) :
    law L a E ≤ 1/2 := by
  have hz : weight U V 0 = 0 := by simp [weight,d.uZero,d.vZero]
  unfold law
  rw [Complex.re_sum,div_le_iff₀ (by positivity : 0 < (Fintype.card G:ℝ)),mul_comm]
  refine le_trans (b := ∑ χ : AddChar G ℂ, majorant (penalty (weight U V) χ)) ?_
    ((sum_majorant _ hz).trans (mul_le_mul_of_nonneg_left d.integrated (by positivity)))
  refine sum_le_sum fun χ _ => (Complex.re_le_norm _).trans ((ht χ).trans (exp_bound _ ?_))
  exact sum_nonneg fun h _ => mul_nonneg (d.nonneg h) (gap_nonneg χ h)

end

end PerfectCovers.Rigidity
