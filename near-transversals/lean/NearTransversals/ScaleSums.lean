module

public import NearTransversals.BinomialMode
public import NearTransversals.Savings
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Payment of the binomial coefficient, compression and the free letters. -/

namespace NearTransversals

open Finset Reveal Real

noncomputable section

variable {n N k j d h : ℕ} {β R lam : ℝ} {s : Savings}

theorem SmallScale.choose (b : SmallScale n N β) (hj : j ≤ k) (hk : k ≤ n) :
    (k.choose j:ℝ) * (β^2)^j ≤ 4^N := by
  have hh : binWeight k (β^2) j ≤ ∑ t ∈ range (k+1), binWeight k (β^2) t :=
    single_le_sum (fun t _ => by unfold binWeight; positivity) (mem_range.mpr (by omega))
  rw [binWeight_sum,add_comm] at hh
  refine hh.trans ((pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_)
  rw [← exp_nat_mul]
  have he : (k:ℝ)*β^2 ≤ N := by
    rw [← b.square,mul_comm (β^2)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _)
  refine (exp_le_exp.mpr he).trans ?_
  rw [← exp_one_pow]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_three]) _

theorem Reveal.Reserve.damping (b : Reserve n N β R (1-lam)) (hl : 0 ≤ lam)
    (hj : n ≤ 4*(k-j)) :
    lam^(k-j) * exp (3*R*β*n*(1-lam)) ≤ 1 := by
  have he : lam ≤ exp (-(1-lam)) := by linarith [add_one_le_exp (-(1-lam))]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl he _) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_one_iff]
  have hc : (n:ℝ) ≤ 4*((k-j:ℕ):ℝ) := by exact_mod_cast hj
  have hh : 3*R*β*n ≤ ((k-j:ℕ):ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right b.small (Nat.cast_nonneg (α := ℝ) n),
      hc,Nat.cast_nonneg (α := ℝ) n]
  linarith only [mul_le_mul_of_nonneg_right hh b.pos]

theorem SmallScale.sqrt_mul (b : SmallScale n N β) :
    √(n:ℝ) * β = √(N:ℝ) := by
  have hb := b.pos
  rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow,
    sq_sqrt (by positivity),sq_sqrt (by positivity),mul_comm,b.square]

theorem nat_sqrt_bound (N : ℕ) {d : ℕ} (hd : d ≤ 4) :
    (√(N:ℝ))^d ≤ 4^N := by
  have hh : (N:ℝ) ≤ 2^N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  refine (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hh) _).trans ?_
  refine (pow_le_pow_right₀ (one_le_sqrt.mpr (one_le_pow₀ (by norm_num))) hd).trans_eq ?_
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (by positivity),← pow_mul,
    Nat.mul_comm, pow_mul]
  norm_num

theorem SmallScale.free_pay (b : SmallScale n N β) (hβ : s.B * β ≤ 1) (hd : d ≤ 4)
    (hh : d ≤ h) :
    (√(n:ℝ))^d * β^h * s.B^h ≤ 4^N * s.B^4 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hh
  have hb := b.pos
  have hs := s.pos
  calc
    _ = (√(n:ℝ)*β)^d * s.B^d * (s.B*β)^m := by rw [pow_add,pow_add,mul_pow,mul_pow]; ring
    _ ≤ 4^N * s.B^4 * 1 := by
      rw [b.sqrt_mul]
      exact mul_le_mul (mul_le_mul (nat_sqrt_bound N hd) (pow_le_pow_right₀ s.one hd)
        (by positivity) (by positivity)) (pow_le_one₀ (by positivity) hβ)
        (by positivity) (by positivity)
    _ = _ := mul_one _

theorem Savings.absorb (s : Savings) (hj : j ≤ N) :
    8^j * (2^35:ℝ)^N * 4^N * 4^N ≤ s.B^N := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hj)
      (by positivity : 0 ≤ (2^35:ℝ)^N)) (by positivity)) (by positivity)).trans ?_
  rw [← mul_pow,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (le_trans (by norm_num) s.plenty) _

end

end NearTransversals
