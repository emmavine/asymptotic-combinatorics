module

public import NearTransversals.MarkedTensor

@[expose] public section

/-! Orthogonal decomposition in one block, including zero projections. -/

namespace NearTransversals

open Contour Finset Prox
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι]

def herm (x y : ι → ℂ) : ℂ := ∑ i, conj (x i) * y i

theorem herm_self (x : ι → ℂ) : herm x x = (energy x : ℂ) := by
  simp only [herm, energy, Complex.ofReal_sum, Complex.conj_mul', Complex.ofReal_pow]

theorem herm_add (x y z : ι → ℂ) : herm x (y+z) = herm x y + herm x z := by
  simp only [herm, Pi.add_apply, mul_add, sum_add_distrib]

theorem herm_sub (x y z : ι → ℂ) : herm x (y-z) = herm x y - herm x z := by
  simp only [herm, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem herm_scale (a b : ℂ) (x y : ι → ℂ) :
    herm (a • x) (b • y) = conj a * b * herm x y := by
  simp only [herm, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem herm_right (b : ℂ) (x y : ι → ℂ) : herm x (b • y) = b * herm x y := by
  simpa using herm_scale 1 b x y

theorem herm_swap (x y : ι → ℂ) : herm x y = conj (herm y x) := by
  simp only [herm, map_sum, map_mul, starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem herm_bound (x y : ι → ℂ) : ‖herm x y‖^2 ≤ energy x * energy y := by
  have hh := dot_bound (fun i => conj (x i)) y
  simp only [Complex.norm_conj] at hh
  exact hh

theorem energy_smul (c : ℂ) (x : ι → ℂ) : energy (c • x) = ‖c‖^2 * energy x := by
  simp only [energy, Pi.smul_apply, norm_smul, mul_pow, mul_sum]

theorem energy_orth {x y : ι → ℂ} (h : herm x y = 0) :
    energy (x+y) = energy x + energy y := by
  apply Complex.ofReal_injective
  have hh : herm y x = 0 := by rw [herm_swap, h, map_zero]
  have hl (u v w : ι → ℂ) : herm (u+v) w = herm u w + herm v w := by
    simp only [herm, Pi.add_apply, map_add, add_mul, sum_add_distrib]
  rw [Complex.ofReal_add, ← herm_self, ← herm_self, ← herm_self, hl, herm_add, herm_add,
    hh, h, add_zero, zero_add]

theorem energy_orth_scaled {x y : ι → ℂ} (h : herm x y = 0) (a b : ℂ) :
    energy (a • x + b • y) = ‖a‖^2 * energy x + ‖b‖^2 * energy y := by
  rw [energy_orth (by rw [herm_scale, h, mul_zero]), energy_smul, energy_smul]

variable {n : ℕ} {u z : Point n}

def perp (u z : Point n) (i : Fin 3) : Fin n → ℂ := block z i - parallelPart u z i

theorem parallel_eq (u z : Point n) (i : Fin 3) :
    parallelPart u z i = overlap u z i • block u i := by
  funext x
  exact mul_comm _ _

theorem perp_add (u z : Point n) (i : Fin 3) :
    perp u z i + parallelPart u z i = block z i := sub_add_cancel _ _

theorem UnitBlocks.parallel_mass (hu : UnitBlocks u) (z : Point n) (i : Fin 3) :
    energy (parallelPart u z i) = ‖overlap u z i‖^2 := by
  have h : energy (block u i) = 1 := hu i
  rw [parallel_eq, energy_smul, h, mul_one]

theorem UnitBlocks.orth (hu : UnitBlocks u) (z : Point n) (i : Fin 3) :
    herm (perp u z i) (parallelPart u z i) = 0 := by
  have h : energy (block u i) = 1 := hu i
  have hh : herm (block u i) (block z i) = overlap u z i := rfl
  rw [parallel_eq, herm_right, herm_swap, perp, herm_sub, parallel_eq,
    herm_right, herm_self, h, Complex.ofReal_one, mul_one, hh, sub_self, map_zero, mul_zero]

theorem UnitBlocks.perp_mass (hu : UnitBlocks u) (hz : UnitBlocks z) (i : Fin 3) :
    energy (perp u z i) = 1 - ‖overlap u z i‖^2 := by
  have hh := energy_orth (hu.orth z i)
  have he : energy (block z i) = 1 := hz i
  rw [perp_add, he, hu.parallel_mass] at hh
  exact eq_sub_of_add_eq hh.symm

theorem other_axis {v : Point n} (hu : UnitBlocks u) (hv : UnitBlocks v) (hz : UnitBlocks z)
    (i : Fin 3) : ‖overlap v z i‖^2 ≤ 2 * (‖overlap v u i‖^2 + (1-‖overlap u z i‖^2)) := by
  have he : energy (block v i) = 1 := hv i
  have hh := herm_bound (block v i) (perp u z i)
  rw [he, one_mul, hu.perp_mass hz] at hh
  have hb : herm (block v i) (parallelPart u z i) = overlap u z i * overlap v u i := by
    rw [parallel_eq, herm_right]
    rfl
  have ha : overlap v z i = herm (block v i) (perp u z i) + overlap u z i * overlap v u i := by
    rw [← hb, ← herm_add, perp_add]
    rfl
  have hc := mul_le_of_le_one_left (norm_nonneg (overlap v u i)) (overlap_bound hu hz i)
  rw [ha]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul]
  have hs := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc 2
  nlinarith only [hh, hs, sq_nonneg (‖herm (block v i) (perp u z i)‖ -
    ‖overlap u z i‖ * ‖overlap v u i‖)]

end

end NearTransversals
