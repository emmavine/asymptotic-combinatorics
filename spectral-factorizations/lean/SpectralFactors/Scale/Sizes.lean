module

public import SpectralFactors.Scale.Ratios

@[expose] public section

/-! Integer block sizes, degrees and minimum sizes of large classes. -/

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

lemma rows_pos : 0 < rows R := pow_pos z.pos_nat _

lemma rows_two : 2 ≤ rows R := by
  have hh : (2:ℝ) ≤ rows R := by rw [rows_cast]; exact z.step (by decide) (by norm_num)
  exact_mod_cast hh

lemma rows_le : rows R ≤ d := by
  have hh : (rows R:ℝ) ≤ d := by rw [rows_cast]; exact z.degree (by decide)
  exact_mod_cast hh

lemma tile_fit : 4*(tile R : ℝ) ≤ d := by
  rw [tile_cast]
  exact z.fit (by norm_num) (by decide)

lemma tile_le : tile R ≤ d := by
  have hh : (tile R:ℝ) ≤ d := by rw [tile_cast]; exact z.degree (by decide)
  exact_mod_cast hh

lemma peak_pos : 0 < peak R := pow_pos z.pos _

lemma peak_fit : 1+8*peak R ≤ d := by
  have hh : 1 ≤ peak R := one_le_pow₀ z.one
  have he : 9*peak R ≤ d := z.fit (by norm_num) (by decide)
  linarith

lemma small_pos : 0 < small R := pow_pos z.pos _

lemma small_fit : small R ^ 2 ≤ d := by
  unfold small
  rw [← pow_mul]
  exact z.degree (by decide)

lemma small_degree : small R ≤ d := z.degree (by decide)

lemma per_pos : 0 < per R d := div_pos z.dpos (by exact_mod_cast z.rows_pos)

lemma per_mul : per R d * rows R = d := div_mul_cancel₀ _ (by exact_mod_cast z.rows_pos.ne')

lemma per_le : per R d ≤ d :=
  div_le_self (by positivity) (show (1:ℝ) ≤ rows R by exact_mod_cast z.rows_pos)

lemma per_fit (hc : c ≤ 1000000) (hi : i ≤ 39000) : c*(R:ℝ)^i ≤ per R d := by
  unfold per
  rw [rows_cast,le_div_iff₀ (pow_pos z.pos _),mul_assoc,← pow_add]
  exact z.fit hc (by omega)

lemma per_large : (R:ℝ)^39000 ≤ per R d := by
  simpa only [one_mul] using z.per_fit (c:=1) (by norm_num) (le_refl 39000)

lemma small_per : small R ≤ tiny R 1000 * per R d := by
  unfold tiny small
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos z.pos _),← pow_add]
  exact (z.monotone (by decide)).trans z.per_large

end Large

end Scale

end

end SpectralFactors
