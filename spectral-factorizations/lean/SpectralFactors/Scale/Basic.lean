module

public import SpectralFactors.Spread.Targets

@[expose] public section

/-! A common integer scale for local tests and transfer errors. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Real Budget

namespace Scale

variable {R d i j : ℕ} {a c N : ℝ}

/-- Separation of the degree, the scale of the bias and the logarithmic test cost. -/
structure Large (R d : ℕ) : Prop where
  big : (1000000:ℝ) ≤ R
  cap : (R:ℝ)^40000 ≤ d
  clock : time d ≤ R

def tiny (R i : ℕ) : ℝ := 1/(R:ℝ)^i
def unit (R : ℕ) : ℝ := 1/(R:ℝ)
def rows (R : ℕ) : ℕ := R^320
def tile (R : ℕ) : ℕ := R^480
def peak (R : ℕ) : ℝ := (R:ℝ)^900
def small (R : ℕ) : ℝ := (R:ℝ)^4000
def weight (R : ℕ) : ℝ := (R:ℝ)^4
def slack (R : ℕ) : ℝ := tiny R 150
def tolerance (R : ℕ) : ℝ := tiny R 130
def precision (R : ℕ) : ℝ := tiny R 128
def error (R : ℕ) : ℝ := tiny R 122
def per (R d : ℕ) : ℝ := d / (rows R : ℝ)

lemma rows_cast (R : ℕ) : (rows R : ℝ) = (R:ℝ)^320 := Nat.cast_pow R 320
lemma tile_cast (R : ℕ) : (tile R : ℝ) = (R:ℝ)^480 := Nat.cast_pow R 480

namespace Large

variable (z : Large R d)
include z

lemma one : 1 ≤ (R:ℝ) := by linarith only [z.big]

lemma pos : 0 < (R:ℝ) := zero_lt_one.trans_le z.one

lemma pos_nat : 0 < R := by exact_mod_cast z.pos

lemma large : 1 ≤ d := by
  have hh := (one_le_pow₀ z.one (n:=40000)).trans z.cap
  exact_mod_cast hh

lemma dpos : 0 < (d:ℝ) := by exact_mod_cast z.large

lemma monotone (hij : i ≤ j) : (R:ℝ)^i ≤ (R:ℝ)^j :=
  pow_le_pow_right₀ z.one hij

lemma scale (hc : c ≤ 1000000) (hij : i < j) : c*(R:ℝ)^i ≤ (R:ℝ)^j := by
  refine le_trans (mul_le_mul_of_nonneg_right (hc.trans z.big) (by positivity)) ?_
  rw [← pow_succ']
  exact z.monotone hij

lemma degree (hi : i ≤ 40000) : (R:ℝ)^i ≤ d := (z.monotone hi).trans z.cap

lemma fit (hc : c ≤ 1000000) (hi : i < 40000) : c*(R:ℝ)^i ≤ d :=
  (z.scale hc hi).trans z.cap

lemma tiny_pos (i : ℕ) : 0 < tiny R i := by
  have := z.pos
  unfold tiny
  positivity

lemma decrease (hij : i ≤ j) : tiny R j ≤ tiny R i :=
  one_div_le_one_div_of_le (pow_pos z.pos _) (z.monotone hij)

lemma absorb (hc : c ≤ 1000000) (hij : i < j) : c*tiny R j ≤ tiny R i := by
  unfold tiny
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (pow_pos z.pos _) (pow_pos z.pos _),one_mul]
  exact z.scale hc hij

lemma tiny_one (i : ℕ) : tiny R i ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ z.one)

lemma step (hi : 0 < i) (hc : c ≤ 1000000) : c ≤ (R:ℝ)^i := by
  simpa only [pow_zero,mul_one] using z.scale hc hi

end Large

end Scale

end

end SpectralFactors
