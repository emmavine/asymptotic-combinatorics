module

public import SpectralFactors.Bias.Tilt

@[expose] public section

/-! The drift of the vertex probabilities at ordinary and high-degree vertices. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)

/-- The expected contribution to the bias from internal edges. -/
def balance (x : V) := f.torque x / (1-f.c)

lemma inner_factor (x : V) :
    |strength R*deg f.F x - strength R*(1-f.c)*deg (Core.inner G f.A) x|
      ≤ 2*tiny R 102*d := by
  rw [mul_assoc (strength R) (1-f.c),← mul_sub,abs_mul,abs_of_pos (strength_pos f.scale)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (strength_le f.scale)).trans (f.residual_bias x)

lemma twice {a : ℝ} (ha : 0 ≤ a) : a/(1-f.c) ≤ 2*a := by
  rw [div_le_iff₀ f.plan.fraction_pos,mul_comm (2:ℝ),mul_assoc]
  exact le_mul_of_one_le_right ha (by linarith only [f.plan.half])

lemma balance_abs (x : V) :
    |f.balance x| ≤ strength R*deg (Core.inner G f.A) x + 4*tiny R 102*d := by
  have he := (abs_le.mp (f.inner_factor x)).2
  have hh := f.torque_abs x
  have hp := mul_pos (f.scale.tiny_pos 102) f.scale.dpos
  have hu := mul_le_mul_of_nonneg_left f.plan.half hp.le
  rw [balance,abs_div,abs_of_pos f.plan.fraction_pos,div_le_iff₀ f.plan.fraction_pos]
  linarith only [he,hh,hu]

lemma balance_high (hx : x ∈ f.marked) :
    |f.balance x-strength R*deg (Core.inner G f.A) x| ≤ 6*tiny R 102*d := by
  have hh := merge (f.torque_high hx) (f.inner_factor x)
  rw [balance,div_sub' f.plan.fraction_pos.ne',abs_div,abs_of_pos f.plan.fraction_pos]
  rw [show (1-f.c)*(strength R*deg (Core.inner G f.A) x) =
    strength R*(1-f.c)*deg (Core.inner G f.A) x by ring]
  apply (f.twice (abs_nonneg _)).trans
  linarith only [hh]

def drift (x : V) := strength R*deg f.H x + f.balance x

lemma drift_abs (x : V) : |f.drift x| ≤ strength R*d + 4*tiny R 102*d := by
  have he := congrArg (fun y : ℝ => strength R*y) (f.total_deg x)
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg (strength_pos f.scale).le (Nat.cast_nonneg _))]
  linarith only [f.balance_abs x,he]

lemma drift_lower (x : V) :
    strength R*d - 2*deg (Core.inner G f.A) x - 4*tiny R 102*d ≤ f.drift x := by
  have he := congrArg (fun y : ℝ => strength R*y) (f.total_deg x)
  have hh := (abs_le.mp (f.balance_abs x)).1
  have hu := mul_le_mul_of_nonneg_right (strength_le f.scale)
    (Nat.cast_nonneg (deg (Core.inner G f.A) x) : (0:ℝ) ≤ _)
  unfold drift
  linarith only [he,hh,hu]

lemma drift_high (hx : x ∈ f.marked) :
    |f.drift x-strength R*d| ≤ 6*tiny R 102*d := by
  rw [drift,show strength R*d = strength R*deg (Core.inner G f.A) x +
    strength R*deg f.H x by rw [← mul_add,f.total_deg],add_comm,add_sub_add_right_eq_sub]
  exact f.balance_high hx

lemma tiny_unit (z : Large R d) : 8*tiny R 102 ≤ Scale.unit R := by
  simpa only [Scale.unit,tiny,pow_one] using z.absorb (c:=8) (i:=1) (j:=102)
    (by norm_num) (by decide)

end Zero.Frame

end

end SpectralFactors
