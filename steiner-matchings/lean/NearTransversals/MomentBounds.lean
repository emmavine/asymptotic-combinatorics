module

public import NearTransversals.Moments
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Centered moment estimates with the additional power at odd indices. -/

namespace NearTransversals

noncomputable section

/-- N counts lines and free positions before removal. -/
structure SmallScale (n N : ℕ) (β : ℝ) : Prop where
  order : 0 < n
  size : 0 < N
  pos : 0 < β
  le : β ≤ 1/16
  square : β^2*n = N

variable {n N i : ℕ} {β : ℝ}

theorem SmallScale.unit (h : SmallScale n N β) : β ≤ 1 := by linarith [h.le]

theorem SmallScale.cube (h : SmallScale n N β) : 6*N ≤ n := by
  have hp := h.pos
  have hu : 6*β^2 ≤ 1 := by nlinarith [h.le]
  have hh := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_assoc, h.square, one_mul] at hh
  exact_mod_cast hh

theorem SmallScale.pay (h : SmallScale n N β) : 24*β^2 ≤ 1 := by
  nlinarith [h.pos, h.le]

theorem SmallScale.factor (h : SmallScale n N β) (hi : i+2 ≤ 3*N) :
    (i+1:ℝ) * 3 ≤ ((n:ℝ)-(i+1)) * (24*β^2) := by
  have ha : (i+1:ℝ) ≤ 3*N := by exact_mod_cast (show i+1 ≤ 3*N by omega)
  have hc : (6:ℝ)*N ≤ n := by exact_mod_cast h.cube
  have hb : (n:ℝ)/2 ≤ (n:ℝ)-(i+1) := by linarith
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg β), h.square, Nat.cast_nonneg (α := ℝ) N]

namespace Moments

def upHalf (i : ℕ) := (i+1)/2

theorem norm_step (hi : i+2 ≤ n) :
    ((n:ℝ)-(i+1)) * ‖centered n (i+2)‖ ≤
      (i+1:ℝ) * (‖centered n i‖ + 2 * ‖centered n (i+1)‖) := by
  have hp : (i+1:ℝ) ≤ n := by exact_mod_cast (show i+1 ≤ n by omega)
  have he := congrArg norm (centered_step hi)
  have he1 : ‖(n:ℂ)-(i+1)‖ = (n:ℝ)-(i+1) := by
    rw [show (n:ℂ)-(i+1) = ((n:ℝ)-(i+1):ℝ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp)]
  have he2 : ‖(i+1:ℂ)‖ = (i+1:ℝ) := by
    rw [show (i+1:ℂ) = (i+1:ℝ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [norm_mul, norm_mul, he1, he2] at he
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [norm_mul, Complex.norm_ofNat] using norm_add_le (centered n i)
    (2 * centered n (i+1))

theorem bound (h : SmallScale n N β) (hi : i ≤ 3*N) :
    ‖centered n i‖ ≤ (24*β^2)^upHalf i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [upHalf]
  | one => rw [centered_one h.order, norm_zero]; positivity
  | more i h0 h1 =>
    have hc := h.cube
    have hi' : i+2 ≤ n := by omega
    have hp : 0 < (n:ℝ)-(i+1) := sub_pos.mpr (by exact_mod_cast (show i+1 < n by omega))
    have hj : upHalf i ≤ upHalf (i+1) := by unfold upHalf; omega
    have hl := (h1 (by omega)).trans (pow_le_pow_of_le_one (by positivity) h.pay hj)
    have hu := h0 (by omega)
    apply le_of_mul_le_mul_left _ hp
    refine (norm_step hi').trans ?_
    have he : upHalf (i+2) = upHalf i + 1 := by unfold upHalf; omega
    rw [he, pow_succ]
    calc
      _ ≤ (i+1:ℝ) * ((24*β^2)^upHalf i + 2*(24*β^2)^upHalf i) := by gcongr
      _ = ((i+1:ℝ)*3) * (24*β^2)^upHalf i := by ring
      _ ≤ ((n:ℝ)-(i+1)) * (24*β^2) * (24*β^2)^upHalf i :=
        mul_le_mul_of_nonneg_right (h.factor hi) (by positivity)
      _ = _ := by ring

theorem geometric (h : SmallScale n N β) (hi : i ≤ 3*N) :
    ‖centered n i‖ ≤ (5*β)^i := by
  have hp := h.pos
  have hu : 5*β ≤ 1 := by linarith [h.le]
  refine (bound h hi).trans ?_
  calc
    _ ≤ ((5*β)^2)^upHalf i := pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg β]) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by positivity) hu (by unfold upHalf; omega)

theorem positive_degree (h : SmallScale n N β) (hi : i ≤ 3*N) (hi' : 0 < i) :
    ‖centered n i‖ ≤ 24*β^2 := by
  refine (bound h hi).trans ?_
  simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ 24*β^2) h.pay
    (show 1 ≤ upHalf i by unfold upHalf; omega)

end Moments

end

end NearTransversals
