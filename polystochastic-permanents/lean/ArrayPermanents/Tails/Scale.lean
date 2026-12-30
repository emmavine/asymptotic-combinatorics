module

public import ArrayPermanents.Tails.Parameters
public import ArrayPermanents.Tails.Statement

@[expose] public section

/-! Absorbing the polynomial in the total number of rows. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings Real Bundles Multi Layers Profiles Charges
open SteinerMatchings.Budget (damp)

namespace Tails

variable {d n k j l N r p : ℕ} {w : Weights d n} {u : Bundle d n}
    {β H τ C α t η δ : ℝ}

def reserve (d : ℕ) : ℝ := 2^(2*d)

theorem reserve_one (d : ℕ) : 1 ≤ reserve d := one_le_pow₀ (by norm_num)

theorem power_scale (hd : 4 ≤ d) (hn : 0 < n) (hN : 0 < N) (hr : r ≤ 2*d) :
    √((n:ℝ)^r) * Scalar.scale d 0 n N ^ r ≤ (d:ℝ)^r * reserve d ^ N := by
  have he := Budget.scale_eq (d := d) (R := 0) (N := N) hn
  rw [Nat.add_zero] at he
  have hp : (1:ℝ) ≤ d*N := by exact_mod_cast Nat.mul_pos (by omega : 0 < d) hN
  have hx : (N:ℝ) ≤ 2^N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have hb := Budget.positive_scale (R := 0) hd hn hN
  calc
    _ ≤ ((d:ℝ)*N)^r := by
      rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,sq_sqrt (by positivity),
        ← pow_mul _ r 2,Nat.mul_comm r 2,pow_mul,← mul_pow,mul_comm (n:ℝ),he,Nat.cast_mul]
      rw [sq]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp)
    _ ≤ _ := by
      rw [mul_pow,reserve]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (pow_le_pow_left₀ (by positivity) hx _).trans ?_
      rw [← pow_mul,Nat.mul_comm N r,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hr) _

end Tails

end

end ArrayPermanents
