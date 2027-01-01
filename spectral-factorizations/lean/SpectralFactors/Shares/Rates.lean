module

public import SpectralFactors.Shares.Set

@[expose] public section

/-! Margins for the flow and the rounding of small counts. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real Budget Scale

namespace Shares

variable {R d r r₀ A B a m k : ℕ} {c : ℝ}

namespace Plan

variable (p : Plan R d r r₀ c)
include p

lemma pos : 0 < c := p.scale.unit_pos.trans_le p.low

lemma cap : c ≤ 1/100 := by linarith only [p.high,p.scale.unit_le]

lemma one : c ≤ 1 := p.cap.trans (by norm_num)

lemma half : 1/2 ≤ 1-c := by linarith only [p.cap]

lemma fraction_pos : 0 < 1-c := by linarith only [p.cap]

lemma margin : Scale.unit R ≤ 1-2*c ∧ 1-2*c ≤ 1-Scale.unit R := by
  constructor <;> linarith only [p.low,p.pos,p.cap]

lemma left : 0 ≤ 1-2*c := p.scale.unit_pos.le.trans p.margin.1

lemma right : 1-2*c ≤ 1 := by linarith only [p.pos]

lemma degree : (r:ℝ) = (1-c)*per R d := by
  have hp : (0:ℝ) < rows R := by exact_mod_cast p.scale.rows_pos
  apply mul_right_cancel₀ hp.ne'
  rw [mul_assoc,p.scale.per_mul]
  have hh : (r₀:ℝ) + (rows R:ℝ)*r = d := by exact_mod_cast p.total
  linarith only [hh,p.fraction]

lemma available : d ≤ 2*(rows R*r) := by
  have hh : (r₀:ℝ) + (rows R:ℝ)*r = d := by exact_mod_cast p.total
  have hh' : (d:ℝ) ≤ 2*(rows R*r : ℝ) := by
    linarith only [p.fraction,hh,mul_le_mul_of_nonneg_right p.cap p.scale.dpos.le,p.scale.dpos]
  exact_mod_cast hh'

lemma reserve : 0 < r₀ := by
  have hh : 0 < (r₀:ℝ) := p.fraction.symm ▸ mul_pos p.pos p.scale.dpos
  exact_mod_cast hh

lemma ordinary : 0 < r := by
  have hh := p.available
  have hd := p.scale.large
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero,Nat.mul_zero] at hh
  omega

end Plan

lemma small_gap (z : Large R d) : small R < (d:ℝ)/4 := by
  have hh : 8*small R ≤ d := z.fit (by norm_num) (by decide)
  linarith only [z.small_pos,hh]

lemma small_error (z : Large R d) :
    small R ≤ Scale.error R*(d:ℝ) := by
  unfold Scale.error small tiny
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos z.pos _),← pow_add]
  exact z.degree (by decide)

lemma large_precision (z : Large R d) {N : ℝ} (hn : small R ≤ N) :
    (1:ℝ) ≤ Scale.error R*N := by
  rw [Scale.error,tiny,one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos z.pos _),one_mul]
  exact (z.monotone (by decide : 122 ≤ 4000)).trans hn

end Shares

end

end SpectralFactors
