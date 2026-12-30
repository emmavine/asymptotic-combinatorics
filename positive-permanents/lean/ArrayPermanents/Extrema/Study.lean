module

public import ArrayPermanents.Extrema.Sizes
public import ArrayPermanents.Extrema.Reverse

@[expose] public section

/-! A uniform upper estimate retaining the local atom and, in dimension three, the density. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {G : Type} [AddCommGroup G] [Fintype G] {w : Weights d n} {a : Labels d n G}
  {ε δ D C : ℝ} {E : Finset (Coord d n)} {m B : ℕ}

def leading (d m : ℕ) : ℝ :=
  (if d = 3 then Real.exp (-(1/(m:ℝ))/2) else 1) / m

theorem leading_one (d : ℕ) : leading d 1 = if d = 3 then Real.exp (-(1:ℝ)/2) else 1 := by
  simp [leading]

theorem leading_two (d : ℕ) :
    leading d 2 = if d = 3 then Real.exp (-(1:ℝ)/4)/2 else 1/2 := by
  by_cases h : d = 3 <;> simp [leading,h]
  norm_num

theorem leading_lower (d : ℕ) (hm : m = 1 ∨ m = 2) : 3/8 ≤ leading d m := by
  rcases hm with rfl | rfl
  · rw [leading_one]
    split <;> linarith [Real.add_one_le_exp (-(1:ℝ)/2)]
  rw [leading_two]
  split <;> linarith [Real.add_one_le_exp (-(1:ℝ)/4)]

theorem density_factor (hn : 0 < n) (hw : Polystochastic w) (hm : m = 1 ∨ m = 2)
    (ha : NearlyRegular a m D) (hc : cost w a ≤ D) (hD : 1 ≤ D)
    (he : 0 < ε) (hs : (6*D+D^2)/n ≤ ε) : multiplier w / m ≤ leading d m + ε := by
  by_cases hd : d = 3
  · subst d
    have hl := density_lower hn hw ha hc hm (by linarith)
    have hh : Real.exp (-density w/2) ≤ Real.exp (-(1/(m:ℝ))/2) + ε := by
      by_cases h : density w ≤ 1/(m:ℝ)
      · have ht := exp_half_difference hw.density_nonneg
          (by positivity : 0 ≤ 1/(m:ℝ))
        rw [abs_of_nonpos (sub_nonpos.mpr h)] at ht
        linarith [(abs_le.mp ht).2]
      exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right he.le)
    rcases hm with rfl | rfl <;> norm_num [multiplier,leading] at hh ⊢ <;> linarith
  simp only [multiplier,leading,if_neg hd]
  exact le_add_of_nonneg_right he.le

structure Study (w : Weights d n) (a : Labels d n G) (E : Finset (Coord d n))
    (m : ℕ) (D ε : ℝ) : Prop extends Control w a E m D ε where
  cases : m = 1 ∨ m = 2
  large : Large w (10*ε)
  nonneg : 0 ≤ law w a E
  atMost : law w a E ≤ 1
  factor : multiplier w / m ≤ leading d m + ε
  bound : value w ≤ multiplier w / m * law w a E + 4*ε

theorem Study.estimate (h : Study w a E m D ε) :
    value w ≤ leading d m * law w a E + 5*ε := by
  linarith [h.bound,mul_le_mul_of_nonneg_right h.factor h.nonneg,
    mul_le_of_le_one_right h.pos.le h.atMost]

theorem Study.upper (h : Study w a E m D ε) : value w ≤ leading d m + 5*ε :=
  h.estimate.trans (add_le_add (mul_le_of_le_one_right
    (by linarith [leading_lower d h.cases]) h.atMost) le_rfl)

theorem Study.near (h : Study w a E m D ε) (hl : leading d m - ε ≤ value w) :
    1-20*ε ≤ law w a E := by
  have hh := leading_lower d h.cases
  linarith [h.estimate,h.pos,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h.atMost)]

theorem ratio_upper (hd : 3 ≤ d) (hn : 0 < n) (hm : m = 1 ∨ m = 2)
    (ha : NearlyRegular a m D) (hD : 1 ≤ D) (he : D/n ≤ ε) :
    Fintype.card G/(n:ℝ) ≤ 1/(m:ℝ) + ε := by
  have hh := (abs_le.mp (ha.order (by omega))).1
  rw [div_le_iff₀ (by positivity)] at he ⊢
  rcases hm with rfl | rfl <;> norm_num at hh ⊢ <;> linarith

end

end ArrayPermanents.Extrema
