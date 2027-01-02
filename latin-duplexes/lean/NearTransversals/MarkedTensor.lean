module

public import NearTransversals.Embedding

@[expose] public section

/-! Identification and size of the normalized marked cubic. -/

namespace NearTransversals

open Finset Prox
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {w : Array3 n}

theorem freeForm_sum (z : Point n) :
    freeForm z = ∑ i, ∑ j, ∑ k, (z (0,i) / (Real.sqrt n : ℂ)) *
      (z (1,j) / (Real.sqrt n : ℂ)) * (z (2,k) / (Real.sqrt n : ℂ)) := by
  rw [freeForm, Fin.prod_univ_three]
  simp only [overlap, center, map_div₀, map_one, Complex.conj_ofReal, one_div,
    map_inv₀, inv_mul_eq_div, ← sum_mul, ← mul_sum]

theorem UnitBlocks.block_norm {z : Point n} (hz : UnitBlocks z) (i : Fin 3) :
    ‖writeVec (block z i)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow]
  exact hz i

theorem unit_center (hn : 0 < n) : UnitBlocks (center n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  intro i
  simp [center, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), hn']

theorem triform_eq_tri (c : Prox.Tensor (Fin n)) (x y z : Fin n → ℂ) :
    triform c x y z = tri c (writeVec x) (writeVec y) (writeVec z) := by
  rw [tri_sum]
  rfl

theorem overlap_bound {x y : Point n} (hx : UnitBlocks x) (hy : UnitBlocks y) (i : Fin 3) :
    ‖overlap x y i‖ ≤ 1 := by
  have hh := dot_bound (fun j => conj (x (i,j))) (fun j => y (i,j))
  simp only [Complex.norm_conj, hx i, hy i, one_mul] at hh
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  exact hh

theorem freeForm_bound (hn : 0 < n) {z : Point n} (hz : UnitBlocks z) :
    ‖freeForm z‖ ≤ 1 := by
  rw [freeForm, norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => overlap_bound (unit_center hn) hz i)

end

end NearTransversals
