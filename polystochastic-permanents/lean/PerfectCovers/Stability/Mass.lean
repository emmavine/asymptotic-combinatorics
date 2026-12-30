module

public import PerfectCovers.Stability.Skeleton
public import PerfectCovers.Directions.Phases

@[expose] public section

/-! The stationary mass of a large count and the cost of dropping low values. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

open Real

variable {A : Finset (Point n)} {ε c δ : ℝ}

theorem factor_pos (hn : 0 < n) : 0 < latinFactor n n := by
  have hf := Nat.factorial_pos n
  unfold latinFactor NearTransversals.falling
  rw [Nat.descFactorial_self]
  positivity

theorem single_le {w : Array3 n} {u : Point n} (hu : Peak w ε u) :
    ‖(‖form w u‖ : ℂ)^n * Z u‖ ≤ ‖form w u‖^n := by
  rw [norm_mul, norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact mul_le_of_le_one_right (by positivity) (Z_le hu.1.1)

theorem mass_lower (hn : 0 < n) (ha : Representatives (graph L) ε AllBlocks A)
    (hb : c * latinTop n ≤ (count L n:ℝ))
    (hf : ‖((count L n:ℝ) / latinFactor n n : ℝ) - (exp (-(1:ℝ)/2):ℂ) *
      stationarySum (graph L) A‖ ≤ exp (-(1:ℝ)/2)*δ*n) :
    (c-δ)*n ≤ ∑ u ∈ A, ‖form (graph L) u‖^n := by
  let E := exp (-(1:ℝ)/2)
  have he : 0 < E := exp_pos _
  have hs : ‖stationarySum (graph L) A‖ ≤ ∑ u ∈ A, ‖form (graph L) u‖^n :=
    (norm_sum_le _ _).trans (sum_le_sum fun u hu => single_le (ha.good u hu).1)
  have hc : c*n*E ≤ (count L n:ℝ) / latinFactor n n := by
    rw [le_div_iff₀ (factor_pos hn)]
    unfold latinTop at hb
    unfold E
    linarith
  have h := norm_le_norm_sub_add (↑((count L n:ℝ) / latinFactor n n):ℂ)
    ((E:ℂ)*stationarySum (graph L) A)
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (factor_pos hn).le),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he] at h
  change ‖(↑((count L n:ℝ) / latinFactor n n):ℂ) - (E:ℂ) * stationarySum (graph L) A‖ ≤
    E*δ*n at hf
  apply le_of_mul_le_mul_left _ he
  linarith only [hc,h,hf,mul_le_mul_of_nonneg_left hs he.le]

theorem power_small {t K : ℝ} (ht : 0 ≤ t) (h : K ≤ (1-t)*n) :
    t^n ≤ exp (-K) := by
  have he : t ≤ exp (-(1-t)) := by linarith [add_one_le_exp (-(1-t))]
  refine (pow_le_pow_left₀ ht he n).trans ?_
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith)

theorem penalty (hk : 0 < κ) (hs : κ ≤ 1) :
    exp (-κ) ≤ 1-κ/2 := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp κ)
    (by linarith : 0 ≤ 1-κ/2)]

def keep (L : Square n) (A : Finset (Point n)) (K : ℝ) :=
  A.filter fun u => (1-‖form (graph L) u‖)*n ≤ K

theorem mass_upper (ha : Representatives (graph L) ε AllBlocks A)
    (h : exp (-κ) ≤ 1-δ) :
    ∑ u ∈ A, ‖form (graph L) u‖^n ≤ (1-δ)*A.card + δ*(keep L A κ).card := by
  calc
    _ ≤ ∑ u ∈ A, ((1-δ) + if (1-‖form (graph L) u‖)*n ≤ κ then δ else 0) := by
      refine sum_le_sum fun u hu => ?_
      split
      · have hb := (ha.good u hu).1.2.2.2.1
        exact (pow_le_one₀ (norm_nonneg _) hb).trans (by linarith)
      · rename_i h'
        rw [add_zero]
        exact (power_small (norm_nonneg _) (not_le.mp h').le).trans h
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,keep]
      ring

end Stability

end

end PerfectCovers
