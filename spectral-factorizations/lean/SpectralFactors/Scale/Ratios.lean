module

public import SpectralFactors.Scale.Basic

@[expose] public section

/-! Separation of tolerances in the estimates on random bits. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real Budget

namespace Scale

variable {R d i j : ℕ} {a c N : ℝ}

namespace Large

variable (z : Large R d)
include z

lemma unit_pos : 0 < unit R := one_div_pos.mpr z.pos

lemma unit_le : unit R ≤ 1/1000000 := one_div_le_one_div_of_le (by norm_num) z.big

lemma weight_pos : 0 < weight R := pow_pos z.pos _

lemma weight_one : 1 ≤ weight R := one_le_pow₀ z.one

lemma weight_cap : 16*(R:ℝ)^2 ≤ weight R := z.scale (by norm_num) (by decide)

lemma noise : tolerance R + 192*slack R*weight R ≤ precision R := by
  have hh : slack R*weight R = tiny R 146 := by
    have := z.pos
    unfold slack weight tiny
    field_simp
  rw [mul_assoc,hh]
  unfold tolerance precision
  linarith only [z.absorb (c:=2) (i:=128) (j:=130) (by norm_num) (by decide),
    z.absorb (c:=384) (i:=128) (j:=146) (by norm_num) (by decide)]

lemma noise_one : tolerance R + 48*slack R*weight R ≤ precision R := by
  have hh := mul_pos (show 0 < slack R from z.tiny_pos _) z.weight_pos
  linarith only [z.noise,hh]

lemma loose : 4*precision R ≤ error R := z.absorb (by norm_num) (by decide)

lemma tile_slack : 8 ≤ slack R^3 * tile R := by
  have hh : slack R^3 * tile R = (R:ℝ)^30 := by
    have := z.pos
    rw [tile_cast]
    unfold slack tiny
    field_simp
  rw [hh]
  exact z.step (by decide) (by norm_num)

lemma slack_le : slack R ≤ unit R/16 := by
  have he : unit R = tiny R 1 := by simp [unit,tiny]
  rw [he,le_div_iff₀ (by norm_num),mul_comm]
  exact z.absorb (by norm_num) (by decide)

lemma heavy_error (hn : small R ≤ N) : weight R*(2*peak R)^2 ≤ precision R*N := by
  have hr := z.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (z.tiny_pos 128).le)
  unfold weight peak precision tiny small
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  convert z.scale (c:=4) (i:=1932) (j:=4000) (by norm_num) (by decide) using 1
  ring

lemma count_left (hn : small R ≤ N) : (R:ℝ)^3100 ≤ N/peak R := by
  unfold peak
  rw [le_div_iff₀ (pow_pos z.pos _),← pow_add]
  exact hn

end Large

end Scale

end

end SpectralFactors
