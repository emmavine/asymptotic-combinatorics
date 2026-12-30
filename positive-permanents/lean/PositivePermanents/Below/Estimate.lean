module

public import PositivePermanents.Below.Correlation
public import PositivePermanents.Sectors.Compare

@[expose] public section

/-! A linear error strictly below second moment two. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Real

namespace Below

variable {d n : ℕ} {w : Weights d n} {u : Point d n} {σ : ℝ}

theorem center (hn : 0 < n) (hw : Polystochastic w) (hs : second w ≤ 2) :
    |multiplier w - 1| ≤ 1/n := by
  rw [multiplier]
  split
  · have hh : density w / 2 ≤ 1/n := by
      rw [le_div_iff₀ (by positivity)]
      unfold second at hs
      linarith
    have hu := Real.exp_le_one_iff.mpr (by linarith [hw.density_nonneg] : -density w/2 ≤ 0)
    exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-density w/2)],
      (sub_nonpos.mpr hu).trans (by positivity)⟩
  simp

theorem estimate (hd : 0 < d) (h : Spectral d) : BelowTwo d := by
  intro ε he
  let t := 1-√(1-ε)
  have ht : 0 < t := by
    refine sub_pos.mpr ?_
    rw [sqrt_lt' zero_lt_one]
    linarith
  obtain ⟨C,hC,N,hN,h⟩ := h
  refine ⟨C*((2/t)^2+2)+1,by positivity,N,hN,?_⟩
  intro n hn w hw hs
  have hn' : 0 < n := by omega
  have hb : CenteredBound w (√(1-ε)) := fun u hu hr =>
    (centered hd hn' hw u hu hr).trans (sqrt_le_sqrt (by linarith))
  have hl := h n hn w hw _ hb
  have hg := center hn' hw (by linarith)
  have hh : exp (-(n:ℝ)*t) ≤ ((2/t)^2+1)/(n:ℝ)^2 :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(n:ℝ)^2)).trans (Envelope.fixed_loss ht hn')
  refine (abs_sub_le _ (multiplier w) _).trans ((add_le_add hl hg).trans ?_)
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) (1/(n:ℝ))) hC.le) _).trans_eq ?_
  field_simp
  ring

end Below

end

end PositivePermanents
