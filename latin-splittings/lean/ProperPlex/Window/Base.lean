module

public import ProperPlex.Translation.Tests
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace ProperPlex.Window
open Finset

noncomputable section

open Stein
variable {Ω J : Type} [Fintype J] {L R N : ℝ} {B : Box Ω J}

def width (N R : ℝ) : ℝ := R^2 / Real.sqrt N
def radius (N R : ℝ) : ℝ := R^3 / Real.sqrt N
def step (N : ℝ) : ℝ := 1 / N^30
def slack (N : ℝ) : ℝ := 1 / N^20
def cost (L : ℝ) : ℝ := 15 * L^4
def gain (L : ℝ) : ℝ := (1/4) / Real.exp (cost L)
def requirement (L : ℝ) : ℝ := 200 * Real.exp (cost L) * L^3

theorem gain_pos (L : ℝ) : 0 < gain L := by unfold gain; positivity

structure Growth (N R : ℝ) : Prop where
  large : 1000 ≤ R
  power : R^1000 ≤ N

namespace Growth

variable (h : Growth N R)
include h

theorem r_pos : 0 < R := by linarith only [h.large]

theorem r_one : 1 ≤ R := by linarith only [h.large]

theorem pow_le (a : ℕ) (ha : a ≤ 1000) : R^a ≤ N :=
  (pow_le_pow_right₀ h.r_one ha).trans h.power

theorem pow_le_sqrt (a : ℕ) (ha : a ≤ 500) : R^a ≤ Real.sqrt N := by
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul]
  exact h.pow_le _ (by omega)

theorem r_le : R ≤ N := by simpa using h.pow_le 1 (by decide)

theorem n_pos : 0 < N := h.r_pos.trans_le h.r_le

theorem n_one : 1 ≤ N := h.r_one.trans h.r_le

theorem width_pos : 0 < width N R := by
  have hn := h.n_pos
  have hr := h.r_pos
  unfold width
  positivity

theorem radius_pos : 0 < radius N R := by
  have hn := h.n_pos
  have hr := h.r_pos
  unfold radius
  positivity

theorem radius_le : radius N R ≤ 1 :=
  div_le_one_of_le₀ (h.pow_le_sqrt 3 (by decide)) (Real.sqrt_nonneg _)

theorem radius_sq : (radius N R)^2 = R^6/N := by
  rw [radius,div_pow,Real.sq_sqrt h.n_pos.le,← pow_mul]

theorem radius_six : (radius N R)^6 = R^18/N^3 := by
  rw [show (6:ℕ) = 2*3 by decide,pow_mul,h.radius_sq,div_pow,← pow_mul]

theorem width_sq : (width N R)^2 = R^4/N := by
  rw [width,div_pow,Real.sq_sqrt h.n_pos.le,← pow_mul]

theorem step_pos : 0 < step N := by have := h.n_pos; unfold step; positivity

theorem step_le : step N ≤ slack N :=
  one_div_le_one_div_of_le (by have := h.n_pos; positivity) (pow_le_pow_right₀ h.n_one (by decide))

end Growth

structure Ready (N R L : ℝ) : Prop extends Growth N R where
  one : 1 ≤ L
  bound : L ≤ R
  need : requirement L ≤ R

namespace Ready

variable (h : Ready N R L)
include h

theorem pos : 0 < L := zero_lt_one.trans_le h.one

theorem compare : L/N ≤ (radius N R)^2 := by
  rw [h.radius_sq]
  exact div_le_div_of_nonneg_right
    (h.bound.trans (le_self_pow₀ h.r_one (by decide))) h.n_pos.le

theorem slope : 3*L*(radius N R)^2 ≤ 1 := by
  rw [h.radius_sq,← mul_div_assoc,div_le_one h.n_pos]
  calc
    _ ≤ R*R*R^6 := by have := h.pos; have := h.r_pos; gcongr; linarith only [h.large]; exact h.bound
    _ = R^8 := by ring
    _ ≤ N := h.pow_le _ (by decide)

end Ready

end

end ProperPlex.Window
