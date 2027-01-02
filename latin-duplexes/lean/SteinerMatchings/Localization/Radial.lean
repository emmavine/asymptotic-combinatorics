module

public import NearTransversals.Transport
public import NearTransversals.Radial
public import NearTransversals.Normalization

@[expose] public section

/-! A radial estimate scaled by the total degree of the test. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real

namespace Localization

variable {δ ρ η α : ℝ} {m : ℕ}

theorem absorb (g : Gaps δ ρ η) :
    3*η*(9/ρ*exp 1) ≤ δ/2 := by
  have hp := g.rpos
  have hη := g.small
  have hr : 1 ≤ 9/ρ := by rw [le_div_iff₀ hp]; linarith [g.rle]
  have h1 : exp 1 ≤ exp 3 := exp_le_exp.mpr (by norm_num)
  have h2 : 9/ρ ≤ (9/ρ)^3 := le_self_pow₀ hr (by decide)
  refine le_trans ?_ g.absorption
  rw [envelope,mul_comm (9/ρ)]
  gcongr
  norm_num

theorem radial (g : Gaps δ ρ η) (r t : ℝ) :
    ((1-δ)*r^2 + 3*η*(1+r+t)^2) * exp (1-r^2-ρ*t^2) ≤ 1-δ/2 := by
  have hp := g.rpos
  have hr : ρ ≤ 1 := by linarith [g.rle]
  have h₁ : r^2 * exp (1-r^2-ρ*t^2) ≤ 1 := by
    have hu : r^2 ≤ exp (r^2 - 1) := by linarith [add_one_le_exp (r^2 - 1)]
    refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]
    linarith [mul_nonneg hp.le (sq_nonneg t)]
  have h₂ : (1+r+t)^2 * exp (1-r^2-ρ*t^2) ≤ 9/ρ*exp 1 := by
    have hu : (1+r+t)^2 ≤ (9 / ρ) * exp (r^2 + ρ*t^2) := by
      have hh := add_one_le_exp (r^2 + ρ*t^2)
      have ht : (1+r+t)^2 ≤ 3*(1+r^2+t^2) := by
        nlinarith [sq_nonneg (1-r),sq_nonneg (r-t),sq_nonneg (1-t)]
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      exact (mul_le_mul_of_nonneg_right ht hp.le).trans (by
        nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg r),mul_nonneg hp.le (sq_nonneg t)])
    refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  have hη := g.small
  rw [add_mul,mul_assoc,mul_assoc (3*η)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr g.le))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
  linarith [absorb g]

theorem power (g : Gaps δ ρ η) (hm : 0 < m) (X Y : ℝ) :
    ((1-δ)*X^2 + 3*η*(√(m:ℝ)+X+α*Y)^2)^m *
      exp (-X^2-ρ*α^2*Y^2) ≤ (m.factorial : ℝ) * (1-δ/2)^m := by
  let s := √(m:ℝ)
  have hs : 0 < s := by unfold s; positivity
  let r := X/s
  let t := α*Y/s
  let v := 1-r^2-ρ*t^2
  have hx : X = s*r := (mul_div_cancel₀ _ hs.ne').symm
  have hy : α*Y = s*t := (mul_div_cancel₀ _ hs.ne').symm
  have hs2 : s^2 = (m:ℝ) := sq_sqrt (by positivity)
  have hv : -X^2-ρ*α^2*Y^2 = (m:ℝ)*(v-1) := by
    calc
      _ = -(s*r)^2 - ρ*(s*t)^2 := by rw [← hx, ← hy]; ring
      _ = -(s^2)*r^2 - ρ*s^2*t^2 := by ring
      _ = _ := by rw [hs2]; unfold v; ring
  have hw : (1-δ)*X^2 + 3*η*(√(m:ℝ)+X+α*Y)^2 =
      (m:ℝ) * ((1-δ)*r^2 + 3*η*(1+r+t)^2) := by
    rw [hx, hy]
    change (1-δ)*(s*r)^2 + 3*η*(s+s*r+s*t)^2 = _
    rw [show s+s*r+s*t = s*(1+r+t) by ring, mul_pow, mul_pow,hs2]
    ring
  have hd := g.drop
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factorial_bound m) (by positivity))
  rw [hv, exp_nat_mul, ← mul_pow, hw, ← mul_pow]
  have hη := g.small
  have hδ := sub_nonneg.mpr g.le
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = ((m:ℝ)*exp (-1)) * (((1-δ)*r^2 + 3*η*(1+r+t)^2)*exp v) := by
      rw [sub_eq_add_neg v 1, exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (radial g r t) (by positivity)

end Localization

end

end SteinerMatchings
