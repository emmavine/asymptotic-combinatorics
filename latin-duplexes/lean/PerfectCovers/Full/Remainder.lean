module

public import PerfectCovers.Full.Gain

@[expose] public section

/-! A uniform bound for all configurations except isolated duplicate triples. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Reveal NearTransversals.Words Function Real

namespace Full

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

variable {n : ℕ} {β R : ℝ} {D : L → ℝ} {k : I → ℕ} {μ : I → Finset L → ℝ}

def leftover (β : ℝ) (D : L → ℝ) (A : I → Finset L) : ℝ :=
  if Wide A ∧ ¬∀ i, Twin A i then soloProduct β D A else 0

theorem leftover_sum (h : ∀ i, Law n R (k i) (μ i))
    (b : SmallBudget n (Fintype.card I) β R D) :
    ∑ A, mass μ A * leftover β D A ≤
      (2^20:ℝ)^Fintype.card I * β^(2*Fintype.card I) / exp (log R/6) := by
  have ht := mul_le_mul_of_nonneg_left (average_scan_bound h b)
    (show (0:ℝ) ≤ 16^Fintype.card I by positivity)
  rw [← mul_pow, show (16:ℝ) * 65536 = 2^20 by norm_num] at ht
  have he : ((β⁻¹)^(2*Fintype.card I) * exp (log R/6)) *
      (∑ A, mass μ A * leftover β D A) ≤ (2^20:ℝ)^Fintype.card I := by
    refine le_trans ?_ ht
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun A _ => ?_
    rw [mul_left_comm _ (mass μ A), mul_left_comm (16^_) (mass μ A)]
    refine mul_le_mul_of_nonneg_left ?_ (mass_pos h _)
    rw [leftover]
    split
    · rename_i ha
      exact remainder_payment b.toCharge ha.1 ha.2
    · rw [mul_zero]
      exact mul_nonneg (by positivity) (expect_nonneg fun σ _ =>
        prod_nonneg fun i _ => unitCost_nonneg b.toCharge _ _)
  have hp := b.pos
  rw [inv_pow, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at he
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact he

variable {w : Array3 n} {a : Point n} {lam : ℝ}

structure AtDegree (n j : ℕ) (β R τ : ℝ) : Prop where
  scale : SmallScale n j β
  one : 1 ≤ R
  small : R*β ≤ 1
  mass : R*τ ≤ β
  pair : R^2*(2*τ) ≤ 1

variable {j : ℕ}

def labels (K : I → Kind) (v : I → Box n) (i : I) := tagged (K i).places (v i)

def chief (w : Array3 n) (a : Point n) (lam : ℝ) (K : I → Kind) : ℂ :=
  ∑ v : I → Box n, (∏ i, Kind.weight w a lam (K i) (v i)) *
    (if ∀ i, Twin (labels K v) i then rowWord a K v else 0)

end Full

end

end PerfectCovers
