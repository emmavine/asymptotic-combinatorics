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

theorem triform_marked (hn : 0 < n) (w : Array3 n) (ζ : ℂ) (z : Point n) :
    triform (coeff w ζ) (block z 0) (block z 1) (block z 2) = marked w ζ z := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hs : (Real.sqrt n : ℂ) ^ 2 = n := by exact_mod_cast Real.sq_sqrt hn'.le
  have hh : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hn').ne'
  have hu : 1 + (‖ζ‖:ℂ) ≠ 0 := by exact_mod_cast (show (1:ℝ) + ‖ζ‖ ≠ 0 by positivity)
  simp only [triform, block, marked, form, freeForm_sum, mul_sum, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [coeff, ← hs]
  field_simp

theorem marked_tri (hn : 0 < n) (w : Array3 n) (ζ : ℂ) (z : Space (Coord n)) :
    tri (cyclicCopy (coeff w ζ)) z z z = 3 * marked w ζ (readVec z) := by
  rw [cyclicCopy_tri, triform_marked hn]

theorem marked_difference (hn : 0 < n) (w : Array3 n) (ζ : ℂ) (x y : Space (Coord n)) :
    ‖marked w ζ (readVec x) - marked w ζ (readVec y)‖ ≤
      ‖tri (cyclicCopy (coeff w ζ)) x x x - tri (cyclicCopy (coeff w ζ)) y y y‖ := by
  rw [marked_tri hn, marked_tri hn, ← mul_sub, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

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

theorem Polystochastic.marked_bound (h : Polystochastic w) (hn : 0 < n)
    (ζ : ℂ) {z : Point n} (hz : UnitBlocks z) :
    ‖marked w ζ z‖ ≤ 1 := by
  rw [← triform_marked hn, triform_eq_tri, tri, read_write, read_write]
  refine (form_bound _ _ _).trans ?_
  rw [hz.block_norm, hz.block_norm, mul_one, mul_one,
    ← sq_le_sq₀ (norm_nonneg _) zero_le_one, pack_sq, one_pow]
  exact (h.flatten hn ζ (block z 0)).trans (hz 0).le

theorem Polystochastic.form_bound (h : Polystochastic w) (hn : 0 < n)
    {z : Point n} (hz : UnitBlocks z) :
    ‖form w z‖ ≤ 1 := by
  simpa [marked] using h.marked_bound hn 0 hz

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
