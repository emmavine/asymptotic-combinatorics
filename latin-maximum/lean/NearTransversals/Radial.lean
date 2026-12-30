module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Scalar estimates with a fixed separation gap

A small part of the Gaussian exponent absorbs the whole error
polynomial, including the tail. No choice depends on the dimension.
-/

namespace NearTransversals.Prox

open Real

noncomputable section

def envelope (ρ : ℝ) : ℝ := exp 3 * (9 / ρ)^3

structure Gaps (δ ρ η : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  reserve : ρ = δ / 100
  small : 0 < η
  unit : η ≤ 1
  absorption : 42 * η * envelope ρ ≤ δ / 2

variable {δ ρ η : ℝ}

theorem choose_gaps (hδ : 0 < δ) (hδ' : δ ≤ 1) : ∃ ρ η, Gaps δ ρ η := by
  let ρ := δ / 100
  have hr : 0 < ρ := by unfold ρ; positivity
  have he : 0 < envelope ρ := by unfold envelope; positivity
  let η := min 1 (δ / (84 * envelope ρ))
  refine ⟨ρ,η,hδ,hδ',rfl,by unfold η; positivity,min_le_left _ _,?_⟩
  have h := (le_div_iff₀ (by positivity : 0 < 84 * envelope ρ)).mp
    (show η ≤ δ / (84 * envelope ρ) from min_le_right _ _)
  linarith

theorem Gaps.rpos (h : Gaps δ ρ η) : 0 < ρ := by
  rw [h.reserve]
  exact div_pos h.pos (by norm_num)

theorem Gaps.rle (h : Gaps δ ρ η) : ρ ≤ 1/100 := by
  rw [h.reserve]
  exact div_le_div_of_nonneg_right h.le (by norm_num)

theorem Gaps.rate (h : Gaps δ ρ η) : 0 < 1 - 3*ρ := by linarith [h.rle]

theorem Gaps.drop (h : Gaps δ ρ η) : 0 < 1 - δ/2 := by linarith [h.le]

theorem radial_max (r t : ℝ) (hr : 0 ≤ ρ) :
    r^6 * exp (3 - 3*r^2 - 3*ρ*t^2) ≤ 1 := by
  have hu : r^2 ≤ exp (r^2 - 1) := by linarith [add_one_le_exp (r^2-1)]
  calc
    _ ≤ exp (r^2 - 1)^3 * exp (3 - 3*r^2 - 3*ρ*t^2) := by
      rw [show r^6 = (r^2)^3 by ring]
      gcongr
    _ = exp (-(3*ρ*t^2)) := by rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
    _ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem radial_envelope (r t : ℝ) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    (1+r+t)^6 * exp (3 - 3*r^2 - 3*ρ*t^2) ≤ envelope ρ := by
  have hb : (1+r+t)^2 ≤ (9 / ρ) * exp (r^2 + ρ*t^2) := by
    have hu := add_one_le_exp (r^2 + ρ*t^2)
    have h1 : (1+r+t)^2 ≤ 3*(1+r^2+t^2) := by
      nlinarith [sq_nonneg (1-r), sq_nonneg (r-t), sq_nonneg (1-t)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_right h1 hr.le).trans (by
      nlinarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg r), mul_nonneg hr.le (sq_nonneg t)])
  calc
    _ ≤ ((9 / ρ) * exp (r^2 + ρ*t^2))^3 * exp (3 - 3*r^2 - 3*ρ*t^2) := by
      rw [show (1+r+t)^6 = ((1+r+t)^2)^3 by ring]
      gcongr
    _ = envelope ρ := by
      rw [mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add, envelope, mul_comm]
      congr 2
      push_cast
      ring

theorem Gaps.radial (h : Gaps δ ρ η) (r t : ℝ) :
    ((1-δ)*r^6 + 42*η*(1+r+t)^6) * exp (3-3*r^2-3*ρ*t^2) ≤ 1-δ/2 := by
  rw [add_mul, mul_assoc, mul_assoc (42*η)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (radial_max r t h.rpos.le)
    (sub_nonneg.mpr h.le)) (mul_le_mul_of_nonneg_left
    (radial_envelope r t h.rpos (by linarith [h.rle])) (mul_nonneg (by norm_num)
    h.small.le))).trans ?_
  linarith [h.absorption]

theorem sixth_perturbation {u r D : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hu' : u ≤ D) (hr' : r ≤ D) (he : |u-r| ≤ η*D) :
    u^6 ≤ r^6 + 6*η*D^6 := by
  have hb := abs_pow_sub_pow_le u r 6
  rw [abs_of_nonneg hu, abs_of_nonneg hr] at hb
  have hD := hu.trans hu'
  have hm := max_le hu' hr'
  have hi := (abs_nonneg _).trans he
  rw [add_comm, ← sub_le_iff_le_add]
  refine ((le_abs_self _).trans hb).trans ?_
  calc
    _ ≤ η*D * (6:ℕ) * D^(6-1 : ℕ) := by gcongr
    _ = _ := by norm_num; ring

end

end NearTransversals.Prox
