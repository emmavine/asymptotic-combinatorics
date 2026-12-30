module

public import NearTransversals.Savings

@[expose] public section

/-! A positive surplus pays two full powers of the small parameter.
The result is deterministic, so no independence from the rewards is needed. -/

namespace NearTransversals.Savings

open Reveal Real

noncomputable section

variable {N u g d m l : ℕ} {β : ℝ} (s : Savings)

def overhead (s : Savings) := s.B^(s.M+24)

theorem overhead_pos : 0 < s.overhead := pow_pos s.pos _

theorem positive_reserve (hp : 0 < β) (hb : s.rate N * β ≤ 1) (hu : N ≤ u+2*g)
    (hd : u ≤ 24*(d+1)) :
    s.B^N ≤ s.overhead * s.rate N^g * (β⁻¹)^(2*d) := by
  have hh : s.rate N ≤ β⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hp).mpr hb
  have hr := s.rate_one N
  by_cases hn : s.M ≤ N
  · have he : s.rate N = s.B^12 := by rw [rate,if_pos hn,s.power]
    have hN : N ≤ s.M+24 + 12*g + 12*(2*d) := by omega
    refine (pow_le_pow_right₀ s.one hN).trans ?_
    rw [pow_add,pow_add,pow_mul s.B 12,pow_mul s.B 12,← he,overhead]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hr) hh _)
      (mul_nonneg (pow_nonneg s.pos.le _) (pow_nonneg (zero_le_one.trans hr) _))
  · have hN : N ≤ s.M+24 := by omega
    exact (pow_le_pow_right₀ s.one hN).trans
      ((le_mul_of_one_le_right s.overhead_pos.le (one_le_pow₀ hr)).trans
        (le_mul_of_one_le_right (mul_nonneg s.overhead_pos.le
          (pow_nonneg (zero_le_one.trans hr) _)) (one_le_pow₀ (hr.trans hh))))

theorem positive_payment (hp : 0 < β) (hb : s.rate N * β ≤ 1) (hu : N ≤ u+2*g)
    (hd : 24*N+u < 24*(l+m)) :
    s.B^N * (β^2)^l ≤ s.overhead * (β^2)^(N+1) * (s.rate N^g * (β⁻¹)^(2*m)) := by
  let d := l+m-(N+1)
  have he : l+m = N+1+d := by unfold d; omega
  have hh := s.positive_reserve hp hb hu (show u ≤ 24*(d+1) by omega)
  apply (mul_le_mul_iff_left₀ (pow_pos (pow_pos hp 2) m)).mp
  rw [mul_assoc, ← pow_add, he, mul_assoc (s.overhead * _), mul_assoc (s.rate _^_),
    pow_mul β⁻¹, inv_pow, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (β^2)^(N+1+d))).trans_eq ?_
  rw [pow_add (β^2) (N+1),pow_mul β⁻¹,inv_pow,inv_pow]
  field_simp

end

end NearTransversals.Savings
