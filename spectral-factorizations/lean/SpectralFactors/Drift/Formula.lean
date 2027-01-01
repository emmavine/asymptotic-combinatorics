module

public import SpectralFactors.Drift.Cross

@[expose] public section

/-! The drift identity and its quantitative error. -/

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

def meanF (x : V) (v : Bool) :=
  ∑ y ∈ nbr f.F x, first (plain f.p) y (f.wF x y v)
def meanH (H : Edges V) (x : V) (v : Bool) :=
  ∑ y ∈ nbr H x, first (plain f.p) y (f.wH x y v)
def combined (x : V) (v : Bool) :=
  f.meanF x v + f.meanH f.D x v + f.z*f.meanH f.J x v

lemma localF (x : V) (v : Bool) :
    (2*side (f.p x) v)*f.meanF x v = (deg f.F x:ℝ) + sign v*f.torque x := by
  rw [meanF,f.inner_mean,mul_div_cancel₀ _ (mul_pos (by norm_num) (f.side_pos x v)).ne']

lemma localH (hh : Simple H) (x : V) (v : Bool) :
    (2*side (f.p x) v)*f.meanH H x v =
      (deg H x:ℝ)*(1+sign v*strength R) := by
  rw [meanH,f.cross_mean hh,num]
  have hp := f.side_pos x v
  field_simp

lemma combine (x : V) (v : Bool) :
    (2*side (f.p x) v)*f.combined x v = (deg f.F x:ℝ) + sign v*f.torque x +
      ((deg f.D x:ℝ)+f.z*deg f.J x)*(1+sign v*strength R) := by
  rw [combined,mul_add,mul_add,f.localF,f.localH f.simpleD,
    mul_left_comm _ f.z,f.localH f.simpleJ]
  ring

lemma required (x : V) (v : Bool) :
    2*side (f.p x) v*((1-f.c)*d) =
      (1-f.c)*deg (Core.inner G f.A) x + sign v*f.torque x +
        (1-f.c)*deg f.H x*(1+sign v*strength R) := by
  rw [mul_left_comm _ (1-f.c),f.conservation]
  have h₁ := congrArg (fun y : ℝ => (1-f.c)*y) (f.total_deg x)
  have h₂ := congrArg (fun y : ℝ => sign v*y) (f.torque_eq x)
  linarith only [h₁,h₂]

lemma discrepancy (x : V) (v : Bool) :
    2*side (f.p x) v*(f.combined x v-(1-f.c)*d) =
      ((deg f.F x:ℝ)-(1-f.c)*deg (Core.inner G f.A) x) +
        (1+sign v*strength R)*f.dev x := by
  rw [mul_sub,f.combine,f.required,dev]
  ring

lemma error_bound (x : V) (v : Bool) :
    2*side (f.p x) v*|f.combined x v-(1-f.c)*d| ≤ 4*tiny R 102*d := by
  have ht := mul_pos (by norm_num : (0:ℝ)<2) (f.side_pos x v)
  have he := abs_add_le ((deg f.F x:ℝ)-(1-f.c)*deg (Core.inner G f.A) x)
    ((1+sign v*strength R)*f.dev x)
  rw [← f.discrepancy,abs_mul,abs_of_pos ht] at he
  exact he.trans ((add_le_add (f.residual_bias x) (f.weighted_dev x v)).trans_eq (by ring))

lemma combined_bound (x : V) (v : Bool) :
    |f.combined x v-(1-f.c)*d| ≤ 8*tiny R 101*d := by
  apply (mul_le_mul_iff_right₀ (div_pos f.scale.unit_pos (by norm_num : (0:ℝ)<2))).mp
  apply (mul_le_mul_of_nonneg_right (f.lower_denom x v) (abs_nonneg _)).trans
  apply (f.error_bound x v).trans
  have := f.scale.pos
  unfold tiny Scale.unit
  exact le_of_eq (by field_simp; ring)

end Zero.Frame

end

end SpectralFactors
