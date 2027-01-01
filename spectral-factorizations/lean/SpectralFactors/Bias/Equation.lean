module

public import SpectralFactors.Bias.Bounds

@[expose] public section

/-! Marginal probabilities, margins and the cost of the atypical sign. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)

/-- Probability of keeping a vertex on its side of the maximum cut. -/
def p (x : V) := ((d:ℝ)+f.drift x)/(2*d)

lemma p_eq (x : V) : f.p x * (2*d) = (d:ℝ)+f.drift x :=
  div_mul_cancel₀ _ (mul_pos (by norm_num) f.scale.dpos).ne'

lemma interior : Reach.Interior R f.p := by
  intro x b
  have hh := abs_le.mp (f.drift_abs x)
  have he := mul_le_mul_of_nonneg_right (tiny_unit f.scale) f.scale.dpos.le
  have hp := f.p_eq x
  have hd := mul_pos (by norm_num : (0:ℝ)<2) f.scale.dpos
  unfold strength at hh
  apply (mul_le_mul_iff_left₀ hd).mp
  cases b <;> simp only [yes,no] <;> linarith only [hp,hh.1,hh.2,he]

lemma margin : Margin f.p (slack R) := f.interior.margin f.scale

lemma p_high (hx : x ∈ f.marked) : |f.p x-(1-Scale.unit R/2)| ≤ 3*tiny R 102 := by
  have hh := abs_le.mp (f.drift_high hx)
  have hp := f.p_eq x
  have hd := mul_pos (by norm_num : (0:ℝ)<2) f.scale.dpos
  unfold strength at hh
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_left₀ hd).mp <;> linarith only [hp,hh.1,hh.2]

lemma loss (x : V) : 1-f.p x ≤ Scale.unit R + 2*deg (Core.inner G f.A) x/(d:ℝ) := by
  have hh := f.drift_lower x
  have he := mul_le_mul_of_nonneg_right (tiny_unit f.scale) f.scale.dpos.le
  have hp := f.p_eq x
  have hn := (Nat.cast_nonneg (deg (Core.inner G f.A) x) : (0:ℝ) ≤ _)
  have hu := mul_pos f.scale.unit_pos f.scale.dpos
  unfold strength at hh
  rw [← sub_le_iff_le_add',le_div_iff₀ f.scale.dpos]
  linarith only [hh,he,hp,hn,hu]

lemma loss_total :
    ∑ x, (1-f.p x) ≤ Scale.unit R*Fintype.card V +
      4*(Core.inner G f.A).card/(d:ℝ) := by
  apply (sum_le_sum (s:=univ) (fun x _ => f.loss x)).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,← mul_sum,
    ← Nat.cast_sum,(f.simple.sub (Core.inner_sub G f.A)).sum_eq (carried_univ _),
    Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end Zero.Frame

end

end SpectralFactors
