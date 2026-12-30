module

public import NearTransversals.ScaleSums

@[expose] public section

/-! A summable majorant independent of the order and of the size. -/

namespace NearTransversals

open Real Reveal

noncomputable section

variable {n k j d h : ℕ} {β lam : ℝ} {s : Savings}

def Savings.cost (s : Savings) := s.B^s.M * s.B^4

theorem Savings.cost_pos (s : Savings) : 0 < s.cost :=
  mul_pos (pow_pos s.pos _) (pow_pos s.pos _)

theorem Savings.combine (s : Savings) {c f e r q t : ℝ} (hf : 0 ≤ f)
    (he : 0 ≤ e) (ht : 0 < t) (hq : 0 < q)
    (h1 : c ≤ 4^(j+h)) (h2 : f ≤ 1) (h3 : t*e*s.B^h ≤ 4^(j+h)*s.B^4)
    (h4 : s.B^j ≤ s.B^s.M*q) (h5 : r ≤ c*f*(2^35)^(j+h)*e/q) :
    r ≤ s.cost/t * (1/8)^j := by
  have hb := s.pos
  have hu := mul_le_mul (mul_le_mul h1 h2 hf (by positivity)) h3 (by positivity) (by positivity)
  have hw := mul_le_mul (s.absorb (N := j+h) (Nat.le_add_right j h))
    (le_refl (s.B^4)) (by positivity) (by positivity)
  rw [pow_add s.B] at hw
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4
    (pow_nonneg hb.le h)) (pow_nonneg hb.le 4)
  have hh : c*f*(2^35)^(j+h)*e*t*8^j*s.B^h ≤ s.cost*q*s.B^h := by
    calc
      _ = 8^j*(2^35)^(j+h)*(c*f*(t*e*s.B^h)) := by ring
      _ ≤ 8^j*(2^35)^(j+h)*(4^(j+h)*1*(4^(j+h)*s.B^4)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = 8^j*(2^35)^(j+h)*4^(j+h)*4^(j+h)*s.B^4 := by ring
      _ ≤ _ := (hw.trans hv).trans_eq (by unfold cost; ring)
  refine h5.trans ?_
  have hp := (mul_le_mul_iff_left₀ (pow_pos hb h)).mp hh
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, div_le_div_iff₀ hq (by positivity)]
  rwa [← mul_assoc]

theorem Savings.term (hr : Reserve n (j+h) β (s.rate (j+h)) (1-lam)) (hl : 0 ≤ lam)
    (hβ : s.B*β ≤ 1) (hd : d ≤ 4) (hh : d ≤ h) (hj : j ≤ k) (hk : k ≤ n)
    (hn : n ≤ 4*(k-j)) :
    (k.choose j:ℝ) * lam^(k-j) * ((2^35:ℝ)^(j+h) *
      exp (3*s.rate (j+h)*β*n*(1-lam)) * β^(2*j+h) /
      exp (log (s.rate (j+h))/6)^j) ≤ s.cost/(√(n:ℝ))^d * (1/8)^j := by
  have hp := hr.scale.pos
  have hn' := hr.scale.order
  refine s.combine (by positivity) (by positivity)
    (by positivity) (by positivity) (hr.scale.choose hj hk) (hr.damping hl hn)
    (hr.scale.free_pay hβ hd hh) (s.rate_save (Nat.le_add_right j h)) ?_
  rw [pow_add β,pow_mul β]
  exact le_of_eq (by ring)

end

end NearTransversals
