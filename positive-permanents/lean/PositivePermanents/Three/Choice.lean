module

public import PositivePermanents.Envelope.Sharp
public import PerfectCovers.Full.Decay

@[expose] public section

/-! Saving a factor of two per row before the trilinear summation. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Reveal PerfectCovers.Full Real

namespace Three

variable {n j : ℕ} {u : Point n} {lam : ℝ} {w : Array3 n}
  {p : Parameters} {s : Savings}

def constant (s : Savings) : ℝ := s.B^s.M * Envelope.price 1 (3*s.M)

theorem one_le_constant (s : Savings) : 1 ≤ constant s :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.one) (Envelope.price_one _ _)

theorem payment (hj : j ≤ n) (hr : Reserve n j (√((j:ℝ)/n)) (s.rate j) (1-lam)) :
    (n.choose j:ℝ) * (√((j:ℝ)/n))^(2*j) * (2^35)^j / exp (log (s.rate j)/6)^j ≤
      s.B^s.M * (1/16)^j := by
  have hh : (4:ℝ) * 2^35 * 16 ≤ s.B :=
    (by norm_num : (4:ℝ) * 2^35 * 16 ≤ 2^128).trans s.plenty
  have he := (pow_le_pow_left₀ (by norm_num) hh j).trans (s.rate_save le_rfl)
  rw [mul_pow,mul_pow] at he
  rw [pow_mul (√(_)),div_pow (1:ℝ),one_pow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hr.scale.choose hj le_rfl) (by positivity)) (by positivity)).trans he

theorem sharp_term (hj : j ≤ n) (hl : 3/4 ≤ lam)
    (hr : Reserve n j (√((j:ℝ)/n)) (s.rate j) (1-lam)) :
    (n.choose j:ℝ) * lam^(n-j) * ((2^35:ℝ)^j *
      exp (3*s.rate j*√((j:ℝ)/n)*n*(1-lam)) * (√((j:ℝ)/n))^(2*j) /
      exp (log (s.rate j)/6)^j) ≤
        constant s * Envelope.rate n (1-lam) * (1/8)^j := by
  let β := √((j:ℝ)/n)
  have hc : n ≤ 4*(n-j) := by have := hr.scale.cube; omega
  have he : lam^(n-j)*exp (3*s.rate j*β*n*(1-lam)) ≤
      exp (-((n:ℝ)*(1-lam))/(8*(1:ℕ))) := by
    have hh := inflate_decay hr (by linarith) hc
    rw [inflation,mul_assoc] at hh
    rw [Nat.cast_one,mul_one,neg_div,exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
    exact hh
  have hs : 3*s.rate j*β*n*(1-lam) ≤ (3*(s.M:ℝ))*β*((n:ℝ)*(1-lam)) := by
    rw [mul_assoc _ (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (s.rate_le j) (by norm_num)) (sqrt_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) hr.pos)
  have ht := Envelope.sharp (by decide : 0 < 1) hr.scale.order hj hl (by positivity) hs he
  have hb := s.pos
  have hx : 0 ≤ lam := by linarith
  refine le_trans (le_of_eq ?_) ((mul_le_mul (payment hj hr) ht
    (by positivity) (by positivity)).trans_eq ?_)
  · unfold β
    ring
  · rw [constant,show (1/8:ℝ)^j = (1/16)^j * 2^j by rw [← mul_pow]; norm_num]
    ring

end Three

end

end PositivePermanents
