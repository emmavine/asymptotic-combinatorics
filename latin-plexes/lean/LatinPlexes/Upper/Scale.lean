module

public import LatinPlexes.Statement

@[expose] public section

/-! The full count and the cost of one deletion. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Upper

variable {n : ℕ}

theorem correction_pos (r : ℕ) : 0 < correction r := Real.exp_pos _

theorem scale_pos (hn : 0 < n) {r k : ℕ} (hr : 0 < r) (hk : k ≤ r*n) :
    0 < scale n r k := by
  have hd := Nat.descFactorial_pos.mpr hk
  have hf := Nat.factorial_pos k
  have he := Nat.factorial_pos r
  unfold scale
  exact mul_pos (by positivity) (correction_pos r)

theorem scale_full (hn : 0 < n) {r : ℕ} (hr : 0 < r) :
    scale n r (r*n) = fullScale n r := by
  unfold scale fullScale
  rw [Nat.descFactorial_self,Nat.cast_mul,mul_pow]
  have h : (0:ℝ) < (r*n).factorial := by exact_mod_cast Nat.factorial_pos _
  have g : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

theorem scale_step (hn : 0 < n) {r k : ℕ} (hr : 0 < r) (hk : k < r*n) :
    scale n r k * (↑(r*n-k : ℕ) : ℝ)^3 =
    scale n r (k+1) * ((k:ℝ)+1) * n := by
  unfold scale
  rw [Nat.descFactorial_succ,Nat.factorial_succ,pow_succ,pow_succ]
  push_cast
  have h := Nat.factorial_pos k
  have g := Nat.factorial_pos r
  field_simp
  ring

theorem scale_near (hn : 0 < n) {r : ℕ} (hr : 0 < r) :
    scale n r (r*n-1) = ((r*n:ℕ) : ℝ) * n * fullScale n r := by
  have hp := Nat.mul_pos hr hn
  have h := scale_step hn hr (Nat.sub_lt hp (by decide : 0 < 1))
  have he : ((r*n-1:ℕ) : ℝ)+1 = ((r*n:ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hp
  rw [Nat.sub_sub_self hp,Nat.sub_add_cancel hp,scale_full hn hr,he,Nat.cast_one,one_pow,mul_one] at h
  rw [h]
  ring

end Upper

end

end LatinPlexes
