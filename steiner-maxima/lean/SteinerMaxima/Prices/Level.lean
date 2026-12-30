module

public import SteinerMaxima.Prices.Budget

@[expose] public section

/-! A majorant increasing fast enough to absorb the free-row term. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Prices

variable {n : ℕ}

variable {T A : ℝ} {j : ℕ}

def stairs (V : ℝ) (j : ℕ) := (V+j)^j / (j.factorial:ℝ)
def level (T : ℝ) (j : ℕ) (A : ℝ) := decay^j * stairs (room T) j * A

theorem stairs_step {V : ℝ} (hv : 0 ≤ V) (j : ℕ) :
    (V+((j:ℝ)+1)) * stairs V j ≤ ((j:ℝ)+1) * stairs V (j+1) := by
  have h : V+j ≤ V+((j:ℝ)+1) := by linarith
  unfold stairs
  rw [Nat.factorial_succ]
  push_cast
  rw [pow_succ']
  field_simp
  gcongr

theorem stairs_exp {V : ℝ} (hv : 0 ≤ V) (j : ℕ) : stairs V j ≤ Real.exp (V+j) :=
  Real.pow_div_factorial_le_exp (V+j) (by positivity) j

theorem level_nonneg (ht : 0 ≤ T) (ha : 0 ≤ A) (j : ℕ) : 0 ≤ level T j A := by
  have h₀ := room_pos ht
  have := decay_pos
  unfold level stairs
  positivity

theorem level_step (ht : 0 ≤ T) (ha : 0 ≤ A) (j : ℕ) :
    (room T+((j:ℝ)+1)) * (decay * level T j A) ≤ ((j:ℝ)+1)*level T (j+1) A := by
  unfold level
  rw [pow_succ']
  have := decay_pos
  convert mul_le_mul_of_nonneg_right (stairs_step (room_pos ht).le j)
    (show 0 ≤ decay * decay^j * A by positivity) using 1 <;> ring

theorem level_free (ht : 0 ≤ T) (ha : 0 ≤ A) (j : ℕ) :
    decay * room T * level T j A ≤ ((j:ℝ)+1)*level T (j+1) A := by
  have h := mul_nonneg decay_pos.le (level_nonneg ht ha j)
  linarith only [level_step ht ha j,h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) h]

theorem level_pin (ht : 0 ≤ T) (ha : 0 ≤ A) (j : ℕ) :
    decay * level T j A ≤ level T (j+1) A := by
  apply (mul_le_mul_iff_right₀ (show 0 < (j:ℝ)+1 by positivity)).mp
  have h := mul_nonneg decay_pos.le (level_nonneg ht ha j)
  linarith only [level_step ht ha j,mul_nonneg (room_pos ht).le h]

lemma level_zero (T A : ℝ) : level T 0 A = A := by simp [level,stairs]

end Prices

end

end SteinerMaxima
