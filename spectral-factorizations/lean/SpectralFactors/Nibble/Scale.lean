module

public import SpectralFactors.Nibble.Skeleton

@[expose] public section

/-! Numerical parameters and the scales of one round. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

def step (a : ℝ) : ℝ := a ^ 60

def err (a z : ℝ) : ℝ := a ^ 16 / z ^ 12

def rate (D : ℕ) (a z : ℝ) : ℝ := step a / (D * z ^ 2)

def shrink (a z : ℝ) : ℝ := z * exp (-step a)

def tol (d : ℕ) (a : ℝ) : ℝ := a ^ 80 * d

def ticket (a : ℝ) : ℝ := 8 * a ^ 516

def load (a : ℝ) : ℝ := 200 * a ^ 316

variable {d D : ℕ} {a z : ℝ}

namespace Scale

variable (q : Scale d D a)

include q

lemma one : a ≤ 1 := by linarith [q.small]

lemma dpos : 0 < (d : ℝ) := by
  by_contra! h
  have he := q.unit
  have ha := q.pos
  have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a ^ 200 by positivity) h
  linarith

lemma Dpos : 0 < (D : ℝ) := by
  have h : (d : ℝ) ≤ 2 * D := by exact_mod_cast q.large
  linarith [q.dpos]

lemma d_nat : 0 < d := by exact_mod_cast q.dpos

lemma D_nat : 0 < D := by exact_mod_cast q.Dpos

lemma d_le : (d : ℝ) ≤ 2 * D := by exact_mod_cast q.large

lemma D_le : (D : ℝ) ≤ d := by exact_mod_cast q.sub

lemma D_one : (1:ℝ) ≤ D := by exact_mod_cast q.D_nat

lemma pow_le {i j : ℕ} (h : i ≤ j) : a ^ j ≤ a ^ i :=
  pow_le_pow_of_le_one q.pos.le q.one h

lemma pow_one {i : ℕ} (h : 1 ≤ i) : a ^ i ≤ a := by
  simpa only [_root_.pow_one] using q.pow_le h

lemma pow_small {i : ℕ} (h : 1 ≤ i) : a ^ i ≤ 1 / 10000 :=
  (q.pow_one h).trans q.small

lemma step_pos : 0 < step a := pow_pos q.pos _

lemma step_le : step a ≤ a := q.pow_one (by decide)

lemma shrink_le (hz : a ≤ z) : shrink a z ≤ z := by
  exact mul_le_of_le_one_right (q.pos.le.trans hz)
    (exp_le_one_iff.mpr (neg_nonpos.mpr q.step_pos.le))

lemma shrink_lower (hz : 2 * a ≤ z) : a ≤ shrink a z := by
  have hw : (1:ℝ) / 2 ≤ exp (-step a) := by
    linarith [Real.add_one_le_exp (-step a), q.step_le, q.small]
  exact (show a = 2 * a * (1 / 2) by ring).le.trans
    (mul_le_mul hz hw (by norm_num) (by linarith [q.pos]))

lemma err_pos (hz : a ≤ z) : 0 < err a z := by
  have ha := q.pos
  have := ha.trans_le hz
  unfold err
  positivity

lemma err_le (hz : a ≤ z) : err a z ≤ a ^ 4 := by
  have ha := q.pos
  have := ha.trans_le hz
  apply (div_le_iff₀ (by positivity : 0 < z ^ 12)).mpr
  rw [show (16:ℕ) = 4 + 12 by decide, pow_add]
  gcongr

lemma err_small (hz : a ≤ z) : 2 * err a z ≤ a := by
  have h : a ^ 3 ≤ 1 / 10000 := q.pow_small (by decide)
  have he := q.err_le hz
  rw [show a ^ 4 = a ^ 3 * a by ring] at he
  linarith [mul_le_mul_of_nonneg_right h q.pos.le, q.pos]

lemma rate_pos (hz : a ≤ z) : 0 < rate D a z := by
  have := q.Dpos
  have := q.pos.trans_le hz
  exact div_pos q.step_pos (by positivity)

lemma rate_le (hz : a ≤ z) : rate D a z ≤ 2 * a ^ 258 := by
  have ha := q.pos
  have := ha.trans_le hz
  refine (div_le_iff₀ (by have := q.Dpos; positivity : 0 < D * z ^ 2)).mpr ?_
  calc
    _ = a ^ 258 * d * a ^ 2 := by
      unfold step
      rw [show a ^ 258 = a ^ 58 * a ^ 200 by ring, mul_assoc (a ^ 58), q.unit]
      ring
    _ ≤ a ^ 258 * (2 * D) * z ^ 2 := by gcongr; exact q.d_le
    _ = _ := by ring

lemma rate_tiny (hz : a ≤ z) : rate D a z ≤ a ^ 80 := by
  have h : a ^ 178 ≤ 1 / 10000 := q.pow_small (by decide)
  refine (q.rate_le hz).trans ?_
  rw [show a ^ 258 = a ^ 80 * a ^ 178 by ring]
  have ha := pow_pos q.pos 80
  linarith [mul_le_mul_of_nonneg_left h ha.le]

lemma rate_step (hz : a ≤ z) : rate D a z ≤ step a :=
  (q.rate_tiny hz).trans (q.pow_le (by decide))

end Scale

end

end SpectralFactors.Nibble
