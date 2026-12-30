module

public import PerfectCovers.Upper.Assembly

@[expose] public section

/-! Comparing the factorial terms and exponential corrections one step from maximum size. -/

namespace PerfectCovers.Upper

open NearTransversals
open scoped Classical

noncomputable section

variable {n m k : ℕ}

theorem factorial_step (hn : 0 < n) :
    (n.factorial:ℝ) = n * ((n-1).factorial:ℝ) := by
  have hh := Nat.factorial_succ (n-1)
  rw [Nat.sub_add_cancel hn] at hh
  exact_mod_cast hh

theorem power_step (hn : 0 < n) (x : ℝ) : x^n = x^(n-1) * x := by
  simpa only [Nat.sub_add_cancel hn] using pow_succ x (n-1)

theorem latin_factor (hn : 0 < n) :
    latinFactor n (n-1) = (n:ℝ)^2 * latinFactor n n := by
  have hh : falling n (n-1) = falling n n := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n 1)
    rw [show n-(n-1) = 1 by omega,Nat.factorial_one,one_mul] at h
    rw [falling,falling,h,Nat.descFactorial_self]
  have hf := Nat.factorial_pos (n-1)
  rw [latinFactor,latinFactor,hh,factorial_step hn,power_step hn n]
  field_simp

theorem steiner_factor (hn : 0 < n) (hm : 3*m = n) :
    steinerFactor n (m-1) = (m:ℝ) * n * steinerFactor n m := by
  have hp : 0 < m := by omega
  have hh : falling n (3*m) = 6 * falling n (3*(m-1)) := by
    have h := Nat.factorial_mul_descFactorial (show 3*(m-1) ≤ n by omega)
    rw [show n-3*(m-1) = 3 by omega,show Nat.factorial 3 = 6 by decide] at h
    rw [falling,falling,hm,Nat.descFactorial_self]
    exact_mod_cast h.symm
  have hf := Nat.factorial_pos (m-1)
  rw [steinerFactor,steinerFactor,hh,factorial_step hp,power_step hp (6*n)]
  field_simp

/-- Below zero the exponential grows by at most the length of the interval. -/
theorem latin_exp (hn : 1 ≤ n) :
    Real.exp (-(((n-1:ℕ):ℝ)^2)/(2*(n:ℝ)^2)) ≤
      Real.exp (-(1:ℝ)/2) + 1/Real.sqrt n := by
  let u := -(((n-1:ℕ):ℝ)^2)/(2*(n:ℝ)^2)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hu : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hx : u - (-(1:ℝ)/2) ≤ 1/n := by
    unfold u
    rw [Nat.cast_sub hn,Nat.cast_one]
    field_simp
    linarith
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1:ℝ)/2-u))
    (Real.exp_pos u).le
  rw [← Real.exp_add,sub_add_cancel] at he
  have hh := mul_le_mul hx (Real.exp_le_one_iff.mpr hu) (Real.exp_pos _).le (by positivity)
  have hr := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp)
    (Real.sqrt_le_self_iff.mpr (Or.inr hn'))
  change Real.exp u ≤ _
  linarith

theorem steiner_exp (hn : 1 ≤ n) (k : ℕ) :
    Real.exp (2*(k:ℝ)/n - 3*(k:ℝ)^2/(n:ℝ)^2) ≤ Real.exp ((1:ℝ)/3) + 1/Real.sqrt n := by
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_right (by positivity))
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  field_simp
  nlinarith [sq_nonneg ((n:ℝ) - 3*k)]

/-- The factor 2 transfers an additive estimate to either limiting exponential. -/
theorem one_step {x F u a C : ℝ} (hC : 0 < C) (hf : 0 ≤ F) (ha : 1/2 ≤ a)
    (hu : u ≤ a + 1/Real.sqrt n) (hx : |x - F * u| ≤ C/Real.sqrt n * F) :
    x ≤ (1 + 2*(C+1)/Real.sqrt n) * (a*F) := by
  have hh := (le_abs_self _).trans hx
  calc
    x ≤ F*u + C/Real.sqrt n * F := by linarith
    _ ≤ F*(a + 1/Real.sqrt n) + C/Real.sqrt n * F :=
      add_le_add_left (mul_le_mul_of_nonneg_left hu hf) _
    _ = a*F + (C+1)/Real.sqrt n * F := by ring
    _ ≤ a*F + ((C+1)/Real.sqrt n * F) * (2*a) := by
      exact add_le_add_right (le_mul_of_one_le_right (by positivity) (by linarith)) _
    _ = (1 + 2*(C+1)/Real.sqrt n) * (a*F) := by ring

theorem latin_transfer : LatinTransfer := by
  intro n hn C x hC hx
  have hf : 0 ≤ latinFactor n (n-1) := by unfold latinFactor falling; positivity
  have ha : 1/2 ≤ Real.exp (-(1:ℝ)/2) := by linarith [Real.add_one_le_exp (-(1:ℝ)/2)]
  unfold latinMain at hx
  refine (one_step hC hf ha (latin_exp hn) hx).trans_eq ?_
  rw [latin_factor hn,latinTop]
  ring

theorem steiner_transfer : SteinerTransfer := by
  intro n hn hd C x hC hx
  have hf : 0 ≤ steinerFactor n (n/3-1) := by unfold steinerFactor falling; positivity
  have ha : 1/2 ≤ Real.exp ((1:ℝ)/3) := by linarith [Real.add_one_le_exp ((1:ℝ)/3)]
  unfold steinerMain at hx
  refine (one_step hC hf ha (steiner_exp hn _) hx).trans_eq ?_
  rw [steiner_factor hn (Nat.mul_div_cancel' hd),steinerTop]
  ring

end

end PerfectCovers.Upper
