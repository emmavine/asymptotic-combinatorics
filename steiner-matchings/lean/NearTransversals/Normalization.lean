module

public import NearTransversals.Radial
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Scale, factorial normalization and loss of Gaussian mass. -/

namespace NearTransversals.Prox

open Real

noncomputable section

def radius (m : ℕ) := Real.sqrt (3 * m)

def lowerMass (A : ℝ) (m : ℕ) := (A^2 * (radius m)^6 * exp (-3))^m

def tripartiteScale : ℝ := (3 * Real.sqrt 3)⁻¹

variable {m : ℕ} {A δ ρ η : ℝ}

theorem radius_pos (hm : 0 < m) : 0 < radius m := by unfold radius; positivity

theorem radius_sq (m : ℕ) : radius m ^ 2 = 3 * m := Real.sq_sqrt (by positivity)

theorem lowerMass_nonneg (A : ℝ) (m : ℕ) : 0 ≤ lowerMass A m := by
  unfold lowerMass
  positivity

theorem tripartiteScale_ge : 1/6 ≤ tripartiteScale := by
  rw [tripartiteScale, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem tripartiteScale_sq : tripartiteScale^2 = 1/27 := by
  rw [tripartiteScale, inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem factorial_bound (n : ℕ) : ((n : ℝ) * exp (-1))^n ≤ n.factorial := by
  have hh := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg (α := ℝ) n) n
  rw [div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))] at hh
  rw [mul_pow, ← exp_nat_mul, mul_neg_one, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  rwa [mul_comm (n.factorial : ℝ)]

theorem lowerMass_latin (m : ℕ) :
    lowerMass tripartiteScale m ≤ (m.factorial : ℝ)^3 := by
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (factorial_bound m) 3)
  rw [lowerMass, tripartiteScale_sq, show radius m ^ 6 = (radius m ^ 2)^3 by ring,
    radius_sq, ← pow_mul, mul_comm m 3, pow_mul]
  congr 1
  rw [mul_pow, mul_pow, ← exp_nat_mul]
  push_cast
  ring_nf

theorem lowerMass_single (m : ℕ) : lowerMass 1 m ≤ ((3*m).factorial : ℝ) := by
  refine le_trans (le_of_eq ?_) (factorial_bound (3*m))
  rw [lowerMass, show radius m ^ 6 = (radius m ^ 2)^3 by ring, radius_sq, pow_mul]
  congr 1
  rw [mul_pow, mul_pow, ← exp_nat_mul]
  push_cast
  ring_nf

theorem Gaps.power (g : Gaps δ ρ η) (hm : 0 < m) (A X Y : ℝ) :
    (A^2 * ((1-δ)*X^6 + 42*η*(radius m+X+η*Y)^6))^m *
      exp (-X^2-ρ*η^2*Y^2) ≤ lowerMass A m * (1-δ/2)^m := by
  let d := radius m
  have hd : 0 < d := radius_pos hm
  let r := X/d
  let t := η*Y/d
  let v := 3-3*r^2-3*ρ*t^2
  have hx : X = d*r := (mul_div_cancel₀ _ hd.ne').symm
  have hy : η*Y = d*t := (mul_div_cancel₀ _ hd.ne').symm
  have hd2 : d^2 = 3*m := radius_sq m
  have hv : -X^2-ρ*η^2*Y^2 = (m:ℝ)*(v-3) := by
    calc
      _ = -(d*r)^2 - ρ*(d*t)^2 := by rw [← hx, ← hy]; ring
      _ = -(d^2)*r^2 - ρ*d^2*t^2 := by ring
      _ = _ := by rw [hd2]; unfold v; ring
  have hw : (1-δ)*X^6 + 42*η*(radius m+X+η*Y)^6 =
      d^6 * ((1-δ)*r^6 + 42*η*(1+r+t)^6) := by
    rw [hx, hy]
    change (1-δ)*(d*r)^6 + 42*η*(d+d*r+d*t)^6 = _
    rw [show d+d*r+d*t = d*(1+r+t) by ring, mul_pow, mul_pow]
    ring
  rw [hv, exp_nat_mul, ← mul_pow, hw, lowerMass, ← mul_pow]
  have hη := g.small
  have hδ := sub_nonneg.mpr g.le
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = (A^2*d^6*exp (-3)) * (((1-δ)*r^6 + 42*η*(1+r+t)^6)*exp v) := by
      rw [sub_eq_add_neg v 3, exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (g.radial r t) (by positivity)

theorem Gaps.mass (g : Gaps δ ρ η) {D : ℕ} (hD : D ≤ 4*m) :
    (1-δ/2)^m / (1-3*ρ)^D ≤ (1-δ/4)^m := by
  have hp := g.rate
  have hρ := g.rpos
  have hd : 0 < 1-δ/4 := by linarith [g.le]
  have h4 : 1 - 12*ρ ≤ (1-3*ρ)^4 := by
    have hu := one_add_mul_le_pow (show (-2:ℝ) ≤ -(3*ρ) by linarith) 4
    norm_num at hu
    linarith
  have he : 1-δ/2 ≤ (1-δ/4) * (1-3*ρ)^4 :=
    le_trans (by rw [g.reserve]; nlinarith [g.pos]) (mul_le_mul_of_nonneg_left h4 hd.le)
  rw [div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ g.drop.le he m).trans ?_
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le (by linarith) hD) (by positivity)

end

end NearTransversals.Prox
