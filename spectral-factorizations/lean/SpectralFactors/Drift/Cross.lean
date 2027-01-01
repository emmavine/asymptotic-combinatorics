module

public import SpectralFactors.Weights.Centers

@[expose] public section

/-! The slight discrepancy produced by the first bisection. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}

def z := 1-2*f.c

lemma z_range : Scale.unit R ≤ f.z ∧ f.z ≤ 1-Scale.unit R := f.plan.margin
lemma z_pos : 0 ≤ f.z := f.plan.left
lemma z_one : f.z ≤ 1 := f.plan.right

def dev (x : V) := (deg f.D x:ℝ) + f.z*deg f.J x - (1-f.c)*deg f.H x

lemma dev_eq (x : V) : f.dev x = -(2*f.c)*((deg f.J x:ℝ)-(deg f.H x:ℝ)/2) := by
  have he : (deg f.J x:ℝ) + deg f.D x = deg f.H x := by exact_mod_cast f.cross_sum x
  unfold dev z
  linarith only [he]

lemma dev_bound (x : V) : |f.dev x| ≤ Scale.error R*d := by
  rw [f.dev_eq,abs_mul,abs_neg,abs_of_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) f.plan.pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [f.plan.cap])).trans
    (f.cross_split x)

lemma conservation (x : V) (v : Bool) :
    2*side (f.p x) v*d = (d:ℝ) + sign v*f.drift x := by
  have he := f.p_eq x
  cases v <;> simp only [yes,no,sign,↓reduceIte,Bool.false_eq_true] <;> linarith only [he]

lemma lower_denom (x : V) (v : Bool) : Scale.unit R/2 ≤ 2*side (f.p x) v := by
  linarith only [f.interior x v]

lemma upper_factor (z : Large R d) (v : Bool) : |1+sign v*strength R| ≤ 2 := by
  have hh := num_range z (strength_abs z) v
  unfold num at hh
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,z.unit_pos]

lemma weighted_dev (x : V) (v : Bool) :
    |(1+sign v*strength R)*f.dev x| ≤ 2*tiny R 102*d := by
  rw [abs_mul]
  have hh := mul_le_mul (upper_factor f.scale v) (f.dev_bound x) (abs_nonneg _)
    (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (f.scale.decrease (by decide : 102 ≤ 122)) (by norm_num))
      f.scale.dpos.le)

lemma torque_eq (x : V) :
    (1-f.c)*f.drift x = (1-f.c)*strength R*deg f.H x + f.torque x := by
  rw [drift,balance,mul_add,mul_div_cancel₀ _ f.plan.fraction_pos.ne',mul_assoc]

end Zero.Frame

end

end SpectralFactors
