module

public import PositivePermanents.Higher.Factor

@[expose] public section

/-! Paying for the full power of the level uniformly over positive orders. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Bundles ArrayPermanents.Multi ArrayPermanents.Layers
open ArrayPermanents.Tagged ArrayPermanents.Profiles ArrayPermanents.Charges
open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real
open SteinerMatchings.Budget (amount damp)

namespace Higher

variable {d n k j l N : ℕ} {w : Weights d n} {u : Bundle d n} {β H Z a t α : ℝ}

def inflation (d : ℕ) (H : ℝ) : ℝ := 8*H^6*√(d:ℝ)

def constant (d : ℕ) (H : ℝ) : ℝ := Envelope.price d (inflation d H)

theorem one_le_constant (d : ℕ) (H : ℝ) : 1 ≤ constant d H :=
  Envelope.price_one _ _

theorem amount_eq (d n j : ℕ) (H y : ℝ) :
    amount n 0 H (Scalar.scale d 0 n j) y =
      inflation d H * √((j:ℝ)/n) * (n*y) := by
  simp only [amount,inflation,Scalar.scale,Nat.add_zero,Nat.cast_zero,add_zero,Nat.cast_mul]
  rw [mul_div_assoc (d:ℝ),sqrt_mul (by positivity)]
  ring

theorem bound_factor (g : Valid w u j (Scalar.scale d 0 n j) H) (hj : j ≤ n) :
    level w (lift u) ^ (n-j) * exp (amount n 0 H (Scalar.scale d 0 n j) (loss w u)) ≤
      constant d H * Envelope.rate n (loss w u) * 2^j := by
  have hd := g.data.dim
  have he : Valid w u (j+d*(n-n)) (Scalar.scale d 0 n j) H := by simpa
  exact Envelope.sharp (by omega : 0 < d) g.data.frame.size hj g.data.frame.large
    (by unfold inflation; positivity : 0 ≤ inflation d H)
    (amount_eq _ _ _ _ _).le (Valid.discount (k:=n) (j:=j) he)

theorem positive_order (b : Tails.Setting d H a t)
    (g : Valid w u j (Scalar.scale d 0 n j) H) (hj : j ≤ n) (l : ℕ) :
    ‖orderTerm w u n l j‖ ≤
      constant d H * Envelope.rate n (loss w u) * (1/2)^j := by
  let R := constant d H * Envelope.rate n (loss w u)
  have hr : 0 ≤ R := mul_nonneg (zero_le_one.trans (one_le_constant _ _))
    (Envelope.rate_pos _ _).le
  have hx : 0 < H := zero_lt_one.trans_le b.gain
  have he : Valid w u (j+d*(n-n)) (Scalar.scale d 0 n j) H := by simpa
  have hh := factor_sum (j:=j) (k:=n) he (mul_nonneg hr (by positivity : 0 ≤ (2:ℝ)^j))
    (bound_factor g hj) le_rfl l
  simp only [Nat.sub_self,Nat.mul_zero,pow_zero,mul_one,add_zero] at hh
  have ho : orderCost d * 2 ≤ H * (1/2) := by
    linarith [(div_le_iff₀ hx).mp b.quarter]
  have hc : 0 < orderCost d := zero_lt_one.trans_le (one_le_cost d)
  apply (mul_le_mul_iff_right₀ (pow_pos hx j)).mp
  refine hh.trans ?_
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ho j) hr
  rw [mul_pow,mul_pow] at h
  change _ ≤ H ^ j * (R * _)
  linarith only [h]

end Higher

end

end PositivePermanents
