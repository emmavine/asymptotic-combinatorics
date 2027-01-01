module

public import SpectralFactors.Bias.Equation

@[expose] public section

/-! The total on the effective side is exactly half the order. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArcMarginals Real Budget Transfer Scale Labels Draw Shares Bits Slack SpectralFactors.Zero

namespace Zero.Frame

variable {V : Type} [Fintype V] {G H : Edges V} {e : Finset V} {x y : V}
variable {d R : ℕ} (f : Frame G R d)

lemma drift_sum (S : Finset V) (hs : S = f.A ∨ S = f.B) :
    ∑ x ∈ S, f.drift x = strength R*(∑ x ∈ S, deg f.H x : ℕ) := by
  simp only [drift,balance,sum_add_distrib,← sum_div,f.torque_sum S hs,zero_div,
    add_zero,← mul_sum,Nat.cast_sum]

lemma p_sum (S : Finset V) :
    (∑ x ∈ S, f.p x)*(2*d) = S.card*(d:ℝ) + ∑ x ∈ S, f.drift x := by
  simp only [sum_mul,f.p_eq,sum_add_distrib,sum_const,nsmul_eq_mul]

lemma effective_sum :
    ∑ x, Rows.target f.A f.p x =
      (∑ x ∈ f.A, f.p x) + ((f.B.card:ℝ) - ∑ x ∈ f.B, f.p x) := by
  rw [← f.cover_AB,sum_union f.disj_A_B]
  congr 1
  · exact sum_congr rfl fun x hx => if_pos hx
  · have hh (x : V) (hx : x ∈ f.B) : Rows.target f.A f.p x = 1-f.p x :=
      if_neg (f.mem_B.mp hx)
    rw [sum_congr rfl hh,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]

lemma total : ∑ x, Rows.target f.A f.p x = (f.k:ℝ) := by
  have ha := f.p_sum f.A
  have hb := f.p_sum f.B
  rw [f.drift_sum _ (.inl rfl),f.cross_edges] at ha
  rw [f.drift_sum _ (.inr rfl)] at hb
  have hc : (f.A.card:ℝ) + f.B.card = 2*f.k := by
    exact_mod_cast f.base.total.trans f.base.order
  rw [f.effective_sum]
  apply mul_right_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) f.scale.dpos).ne'
  linarith only [ha,hb,congrArg (fun y : ℝ => y*d) hc]

theorem rows_exist [Nonempty V] (I : Type) [Fintype I] :
    ∃ P : FinProd, Nonempty (Rows.Survey P I f.A (tile R) f.k f.p (slack R)) :=
  Rows.build I f.base.left_tile f.base.right_tile f.margin f.scale.tile_slack f.total

end Zero.Frame

end

end SpectralFactors
