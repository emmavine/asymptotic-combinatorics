module

public import RainbowMatchings.Factors.Basic

@[expose] public section

/-! Uniform errors for the first two approximations to the product. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Equation Solution

namespace Factors

variable {L n j d : ℕ} {a g C R : ℝ} {f : ℕ → ℝ}

theorem first (hj : 16*j ≤ n) :
    |D n j - 1| ≤ 2*(j:ℝ)^2*2^j/n := by
  rw [abs_of_nonneg (sub_nonneg.mpr (bounds hj).1)]
  induction j with
  | zero => simp [D]
  | succ k ih =>
    have hn : (2:ℝ) ≤ n := by exact_mod_cast show 2 ≤ n by omega
    have ht : 0 < (n:ℝ)-1 := by linarith
    have hp := ih (by omega)
    have hq : D n (k+1) - D n k ≤ 2^(k+1) * ((3*(k:ℝ)+1)/n) := by
      rw [increment hj]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
        (zero_le_one.trans (bounds hj).1)).trans
        (mul_le_mul_of_nonneg_right (bounds hj).2 (by positivity))
    have hx : 2*(k:ℝ)^2*2^k/n + 2^(k+1) * ((3*(k:ℝ)+1)/n) ≤
        2*((k:ℝ)+1)^2*2^(k+1)/n := by
      rw [← mul_div_assoc,← add_div,pow_succ (2:ℝ) k]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [show 0 ≤ ((k:ℝ)^2+k+1)*2^k by positivity]
    rw [Nat.cast_succ]
    linarith

theorem error_step (hj : 16*(j+1) ≤ n) :
    |(D n (j+1)-1-U (j+1)/n) - (D n j-1-U j/n)| ≤
      10*((j:ℝ)+1)^3*2^(j+1)/(n:ℝ)^2 := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast show 2 ≤ n by omega
  have ht : 0 < (n:ℝ)-1 := by linarith
  have he : (D n (j+1)-1-U (j+1)/n) - (D n j-1-U j/n) =
      (D n (j+1)-1)*((3*(j:ℝ)+1)/n) - D n (j+1)*(2*(j:ℝ)^2/(n*(n-1:ℝ))) := by
    rw [U_next]
    linear_combination increment hj
  rw [he]
  refine (abs_sub _ _).trans ?_
  have hd := zero_le_one.trans (bounds hj).1
  have hp := first hj
  rw [Nat.cast_succ] at hp
  rw [abs_mul,abs_mul,abs_of_nonneg hd,
    abs_of_nonneg (by positivity : 0 ≤ (3*(j:ℝ)+1)/n),
    abs_of_nonneg (by positivity : 0 ≤ 2*(j:ℝ)^2/(n*(n-1:ℝ)))]
  have he' : 2*(j:ℝ)^2/(n*(n-1:ℝ)) ≤ 4*(j:ℝ)^2/(n:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 ≤ (j:ℝ)^2 * n * (n-2:ℝ) from
      mul_nonneg (by positivity) (sub_nonneg.mpr hn)]
  calc
    _ ≤ 2*((j:ℝ)+1)^2*2^(j+1)/n*((3*(j:ℝ)+1)/n) +
        2^(j+1) * (4*(j:ℝ)^2/(n:ℝ)^2) :=
      add_le_add (mul_le_mul_of_nonneg_right hp (by positivity))
        (mul_le_mul (bounds hj).2 he' (by positivity) (by positivity))
    _ ≤ _ := by
      rw [div_mul_div_comm,← pow_two (n:ℝ),← mul_div_assoc,← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : 0 ≤ (4*(j:ℝ)^3+12*(j:ℝ)^2+20*j+8)*2^(j+1) := by positivity
      linarith

theorem second (hj : 16*j ≤ n) :
    |D n j - 1 - U j / n| ≤ 20*(j:ℝ)^3 * 2^j/(n:ℝ)^2 := by
  induction j with
  | zero => simp [D,U]
  | succ k ih =>
    have hp := ih (by omega)
    have ht := error_step hj
    rw [Nat.cast_succ]
    have he : 20*(k:ℝ)^3 * 2^k/(n:ℝ)^2 ≤ 10*((k:ℝ)+1)^3*2^(k+1)/(n:ℝ)^2 := by
      rw [pow_succ (2:ℝ) k]
      calc
        _ = 10*(k:ℝ)^3*(2^k*2)/(n:ℝ)^2 := by ring
        _ ≤ _ := by gcongr; linarith
    have hu := abs_sub_le (D n (k+1)-1-U (k+1)/n) (D n k-1-U k/n) 0
    rw [sub_zero,sub_zero] at hu
    refine hu.trans ((add_le_add ht (hp.trans he)).trans_eq ?_)
    ring

theorem cube (j : ℕ) : (j:ℝ)^3 ≤ 4^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rcases j with _|(_|j)
    · norm_num
    · norm_num
    rw [pow_succ (4:ℝ)]
    change (↑(j+2):ℝ)^3 ≤ 4^(j+2) at ih
    change (↑(j+2+1):ℝ)^3 ≤ 4^(j+2)*4
    push_cast at ih ⊢
    linarith [sq_nonneg (j:ℝ),show 0 ≤ (j:ℝ)^3 by positivity, Nat.cast_nonneg (α:=ℝ) j]

theorem square (j : ℕ) : (j:ℝ)^2 ≤ 4^j := by
  have he : (j:ℝ) ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
  refine (pow_le_pow_left₀ (by positivity) he 2).trans_eq ?_
  rw [← pow_mul,mul_comm,pow_mul]
  norm_num

end Factors

end

end RainbowMatchings
