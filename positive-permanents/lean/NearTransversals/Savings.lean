module

public import NearTransversals.Compression
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Uniform choices for the gain factor at every nonempty profile size. -/

namespace NearTransversals

open Real Reveal
open scoped BigOperators

noncomputable section

structure Savings where
  B : ℝ
  M : ℕ
  plenty : 2^128 ≤ B
  power : (M:ℝ) = B^12

namespace Savings

def standard : Savings where
  B := 2^128
  M := (2^128)^12
  plenty := le_rfl
  power := by norm_num

variable (s : Savings)

def rate (N : ℕ) : ℝ := if s.M ≤ N then s.M else 1

structure Fits (α ε : ℝ) : Prop where
  length : 3*α*(48*s.M)^2 ≤ 1
  loss : 2*ε*(s.M:ℝ)^2 ≤ 1

theorem one : 1 ≤ s.B := (show (1:ℝ) ≤ 2^128 by norm_num).trans s.plenty
theorem pos : 0 < s.B := zero_lt_one.trans_le s.one
theorem threshold : (1:ℝ) ≤ s.M := by rw [s.power]; exact one_le_pow₀ s.one
theorem mpos : 0 < (s.M:ℝ) := zero_lt_one.trans_le s.threshold

theorem rate_one (N : ℕ) : 1 ≤ s.rate N := by
  rw [rate]
  split
  · exact s.threshold
  · exact le_rfl

theorem rate_le (N : ℕ) : s.rate N ≤ s.M := by
  rw [rate]
  split
  · exact le_rfl
  · exact s.threshold

theorem rate_size {N : ℕ} (h : 0 < N) : s.rate N ≤ N := by
  rw [rate]
  split
  · exact_mod_cast ‹s.M ≤ N›
  · exact_mod_cast h

theorem rate_large {N : ℕ} (h : s.M ≤ N) : exp (log (s.rate N)/12) = s.B := by
  rw [rate,if_pos h,s.power,log_pow]
  norm_num
  exact exp_log s.pos

theorem rate_save {N j : ℕ} (hj : j ≤ N) :
    s.B^j ≤ s.B^s.M * exp (log (s.rate N)/6)^j := by
  by_cases h : s.M ≤ N
  · have he : s.B ≤ exp (log (s.rate N)/6) := by
      conv_lhs => rw [← s.rate_large h]
      exact exp_le_exp.mpr (by linarith [log_nonneg (s.rate_one N)])
    exact (pow_le_pow_left₀ s.pos.le he j).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ s.one))
  · rw [rate,if_neg h,log_one,zero_div,exp_zero,one_pow,mul_one]
    exact pow_le_pow_right₀ s.one (by omega)

variable {s} {α ε : ℝ} {n N : ℕ} {τ : ℝ}

theorem Fits.small (h : s.Fits α ε) (hn : 0 < n) (hN : (N:ℝ) ≤ 3*α*n) :
    (s.M:ℝ) * √((N:ℝ)/n) ≤ 1/48 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have he := (div_le_iff₀ hn').mpr hN
  have ht := (mul_le_mul_of_nonneg_right he (sq_nonneg (48*s.M:ℝ))).trans h.length
  rw [← sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 1/48),mul_pow,sq_sqrt (by positivity)]
  linarith only [ht]

theorem Fits.reserve (h : s.Fits α ε) (hn : 0 < n) (hp : 0 < N)
    (hN : (N:ℝ) ≤ 3*α*n) (ht : 0 ≤ τ) (he : τ ≤ ε) :
    Reserve n N (√((N:ℝ)/n)) (s.rate N) τ := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hm := s.threshold
  have hb := h.small hn hN
  refine ⟨⟨hn,hp,by positivity,?_,?_⟩,s.rate_one _,s.rate_size hp,?_,ht,?_⟩
  · exact (le_mul_of_one_le_left (sqrt_nonneg _) hm).trans (hb.trans (by norm_num))
  · rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hn'.ne']
  · exact (mul_le_mul_of_nonneg_right (s.rate_le N) (sqrt_nonneg _)).trans hb
  · rw [mul_comm]
    exact (mul_le_mul (by gcongr) (pow_le_pow_left₀ (zero_le_one.trans (s.rate_one N))
      (s.rate_le N) 2) (sq_nonneg _) (mul_nonneg (by norm_num) (ht.trans he))).trans h.loss

theorem Fits.beta (h : s.Fits α ε) (hn : 0 < n) (hN : (N:ℝ) ≤ 3*α*n) :
    s.B * √((N:ℝ)/n) ≤ 1 := by
  have hm : s.B ≤ s.M := by
    rw [s.power]
    exact le_self_pow₀ s.one (by decide)
  exact (mul_le_mul_of_nonneg_right hm (sqrt_nonneg _)).trans ((h.small hn hN).trans (by norm_num))

end Savings

end

end NearTransversals
