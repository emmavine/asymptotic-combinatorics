module

public import SpectralFactors.Entropy.Budget

@[expose] public section

/-! Controlling the typical sign by the missing mass of each marginal. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero Letters Pulse Dealer 

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)
variable {v w h : Bool} {t : ℝ} {a b : V → Bool} {S : Finset V}
variable {I : Type} [Fintype I] {P : FinProd} {α β γ : ℝ}
variable {i j : I} {B : I → V → Bool} {g : Finset V}
variable {s t : V}
variable {C Q : I → Edges V} {q : I → ℕ}
variable [Nonempty V]

def vertexCost (x : V) := 2*log (Budget.base d)*(1-f.p x)

lemma p_pos (x : V) : 0 < f.p x := f.side_pos x true
lemma p_le (x : V) : f.p x ≤ 1 := f.side_le x true

lemma inverse_bound (x : V) : 1/f.p x ≤ Budget.base d := by
  apply le_trans _ ((four_le f.scale).trans (le_base d))
  apply (one_div_le_one_div_of_le (div_pos f.scale.unit_pos (by norm_num : (0:ℝ) < 4))
    (f.interior x true)).trans
  unfold Scale.unit
  have := f.scale.pos
  exact le_of_eq (by field_simp)

lemma vertex_nonneg (x : V) : 0 ≤ f.vertexCost x :=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (log_one_le f.scale)))
    (sub_nonneg.mpr (f.p_le x))

lemma log_small (x : V) (hh : f.p x ≤ 1/2) : -log (f.p x) ≤ f.vertexCost x := by
  have hp := f.p_pos x
  have he := log_le_log (by positivity) (f.inverse_bound x)
  rw [one_div,log_inv] at he
  apply he.trans
  have hl := zero_le_one.trans (log_one_le f.scale)
  unfold vertexCost
  linarith only [mul_le_mul_of_nonneg_left hh hl]

lemma log_large (x : V) (hh : 1/2 ≤ f.p x) : -log (f.p x) ≤ f.vertexCost x := by
  have hp := f.p_pos x
  have he := Real.log_le_sub_one_of_pos (show 0 < 1 / f.p x by positivity)
  rw [one_div,log_inv] at he
  have hl := sub_nonneg.mpr (f.p_le x)
  have hc : (f.p x)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
  have hu := mul_le_mul_of_nonneg_right hc hl
  have hv := mul_le_mul_of_nonneg_right (log_one_le f.scale) hl
  rw [mul_sub,mul_one,inv_mul_cancel₀ hp.ne'] at hu
  unfold vertexCost
  linarith only [he,hu,hv]

lemma log_cost (x : V) : -log (f.p x) ≤ f.vertexCost x :=
  (le_total (f.p x) (1/2)).elim (f.log_small x) (f.log_large x)

lemma loss_global (hn : Near G (Scale.unit R)) :
    (d:ℝ) * (∑ x, (1-f.p x)) ≤ 6*Scale.unit R*G.card := by
  have hh := mul_le_mul_of_nonneg_left f.loss_total f.scale.dpos.le
  rw [mul_add,mul_div_cancel₀ _ f.scale.dpos.ne'] at hh
  have hu := congrArg (fun y : ℝ => Scale.unit R*y) f.base.half_edges
  linarith only [hh,f.base.inner_near hn,hu]

lemma vertex_total (hn : Near G (Scale.unit R)) :
    (d:ℝ) * (∑ x, f.vertexCost x) ≤ 12*tax G R d := by
  have hp := mul_le_mul_of_nonneg_left (f.loss_global hn) (zero_le_one.trans (log_one_le f.scale))
  unfold vertexCost tax costScale
  rw [← mul_sum]
  linarith only [hp]

end Zero.Frame

end

end SpectralFactors
