module

public import PerfectCovers.Rounding.Rays

@[expose] public section

/-! Products and inverses preserve flatness with explicit costs in the Latin constraint. -/

namespace PerfectCovers.Half

open NearTransversals Finset
open scoped Classical

noncomputable section

open NearTransversals.Geometry
open scoped ComplexConjugate

variable {n : ℕ} {L : Square n} {u v w z : Point n}
  {A B : Finset (Point n)} {K M N P R δ ε : ℝ}

theorem productAt_mul (L : Square n) (u v : Point n) (p : Cell n) :
    productAt L (u*v) p = productAt L u p * productAt L v p := by
  simp only [productAt,Pi.mul_apply,prod_mul_distrib]

theorem productAt_conj (L : Square n) (u : Point n) (p : Cell n) :
    productAt L (conjugate u) p = conj (productAt L u p) := by
  simp only [productAt,conjugate,map_prod]

theorem flat.product_norm (hu : flat u) (L : Square n) (p : Cell n) :
    ‖productAt L u p‖ = 1 := by
  rw [productAt,norm_prod]
  exact prod_eq_one fun _ _ => hu _

theorem faithful.mono (h : faithful L M u) (he : M ≤ N) : faithful L N u :=
  ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))⟩

theorem faithful.conj (h : faithful L M u) : faithful L M (conjugate u) := by
  refine ⟨h.1.conj,le_trans (le_of_eq ?_) h.2⟩
  apply sum_congr rfl
  intro p _
  rw [productAt_conj,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,map_one]

theorem faithful.mul (hu : faithful L M u) (hv : faithful L N v) :
    faithful L (2*(M+N)) (u*v) := by
  have he (p : Cell n) : ‖productAt L (u*v) p - 1‖^2 ≤
      2*(‖productAt L u p - 1‖^2+‖productAt L v p - 1‖^2) := by
    rw [productAt_mul]
    refine le_trans (square_split _ (productAt L v p) 1) ?_
    have ht (x y : ℂ) : x*y-y = (x-1)*y := by ring
    rw [ht,norm_mul,hv.1.product_norm,mul_one]
  refine ⟨hu.1.mul hv.1,(sum_le_sum (s := univ) (fun p _ => he p)).trans ?_⟩
  rw [← mul_sum,sum_add_distrib]
  change 2*(slack L u + slack L v) ≤ _
  linarith only [hu.2,hv.2]

theorem faithful.one (L : Square n) (h : 0 ≤ M) : faithful L M 1 :=
  (unit_example L).mono h

end

end PerfectCovers.Half
