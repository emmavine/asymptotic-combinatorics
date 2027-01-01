module

public import PlexMaximum.Rare.Budget
public import PlexMaximum.Rare.Witness

@[expose] public section

/-! Exponential sparsity with an explicit finite loss in the exponent. -/

namespace PlexMaximum.Rare

open NearTransversals Finset
open scoped Classical

noncomputable section

open Real LatinPlexes

def reference (n : ℕ) : ℝ :=
  ((((2*n).factorial):ℝ)^2) / ((n:ℝ)^(2*n) * 2^(3*n))

def penalty (n : ℕ) : ℝ :=
  -log (9/8)*n + (1+8*⌈√(12*(n:ℝ))⌉₊)*log 2

theorem penalty_eq (n : ℕ) :
    exp (penalty n) * ((9:ℝ)/8)^n = 2 * (2^(2*extra (2*n)))^4 := by
  have he : extra (2*n) = ⌈√(12*(n:ℝ))⌉₊ := by
    unfold extra
    rw [show 6*((2*n:ℕ):ℝ) = 12*(n:ℝ) by push_cast; ring]
  let a := extra (2*n)
  have hh : penalty n = -((n:ℝ)*log (9/8)) + log 2 + ((2*a:ℕ):ℝ)*log 2*4 := by
    unfold penalty a
    rw [he]
    push_cast
    ring
  rw [hh,exp_add,exp_add,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 9/8),
    exp_log (by norm_num : (0:ℝ) < 2),mul_comm _ (4:ℝ)]
  rw [show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,exp_nat_mul,exp_nat_mul,
    exp_log (by norm_num : (0:ℝ) < 2)]
  unfold a
  field_simp

theorem normalize {n : ℕ} (hn : 0 < n) {k : ℝ}
    (h : k * 2^(3*n) * ((9:ℝ)/8)^n ≤ 2 * budget (2*n)) :
    k ≤ reference n * exp (penalty n) := by
  have hs := h.trans (mul_le_mul_of_nonneg_left (budget_bound (show 0 < 2*n by omega))
    (by norm_num))
  have hi : 2 / ((2*n:ℕ):ℝ) = (n:ℝ)⁻¹ := by push_cast; field_simp
  rw [hi,inv_pow] at hs
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((9:ℝ)/8)^n)
  rw [mul_assoc,penalty_eq,reference]
  field_simp at hs ⊢
  linarith only [hs]

theorem rare_of_bounds (hw : WeightedBound) (hl : LiftBound)
    {q : ℕ} [NeZero q] (a : Fin (3*q) ≃ Letter q) (ho : Odd q) :
    LatinPlexes.IsLatin (twist a) ∧ 0 < full (twist a) 2 ∧
      (full (twist a) 2:ℝ) ≤ reference (3*q) * exp (penalty (3*q)) :=
  ⟨twist_latin a,duplex_pos a ho,normalize (by have := NeZero.pos q; omega) (hl hw profile a)⟩

theorem penalty_le {n : ℕ} (hn : 1 ≤ n) :
    penalty n ≤ -log (9/8)*n + 41 * √(n:ℝ) * log 2 := by
  have h₁ : 1 ≤ √(n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    simpa using (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have h₂ : √(12*(n:ℝ)) ≤ 4 * √(n:ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 12)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (by positivity)
  have h₃ := Nat.ceil_lt_add_one (by positivity : 0 ≤ √(12*(n:ℝ)))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith)
    (Real.log_nonneg (by norm_num)))

end

end PlexMaximum.Rare
