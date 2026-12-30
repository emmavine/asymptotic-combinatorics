module

public import RainbowMatchings.Circle.Bound
public import ArrayPermanents.Radial.Ratio

@[expose] public section

/-! The two square-free tests and the total factorial normalization. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model

namespace Circle

variable {n : ℕ} {s : Fin n} {χ : Coloring n}

open ArrayPermanents.Radial

theorem test_bound (hn : 0 < n) (y : Space (Twin n)) :
    ‖amplified ArrayPermanents.Multi.test (readVec y)‖ ≤ ‖y‖^(2*n) := by
  obtain ⟨r,z,hz,he,hv⟩ := normalize (by decide : 0 < 2) hn y
  have ht (i : Fin 2) : ‖Laws.test ∅ (z i)‖ ≤ 1 := by
    simpa [Laws.test, blockTest] using blockTest_unit (hz i)
  have hq : ‖ArrayPermanents.Multi.test (stretch r z)‖ ≤ ‖∏ i, r i‖^n := by
    change ‖∏ i, Laws.test ∅ (r i • z i)‖ ≤ _
    simp_rw [test_smul,prod_mul_distrib,prod_pow,norm_mul,norm_pow]
    apply mul_le_of_le_one_right (by positivity)
    rw [norm_prod]
    rw [Fin.prod_univ_two]
    exact (mul_le_mul (ht 0) (ht 1) (norm_nonneg _) zero_le_one).trans (by norm_num)
  rw [amplified,he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (cst_pos (by decide : 0 < 2)),pow_mul]
  refine (mul_le_mul_of_nonneg_left hq (pow_nonneg (cst_pos (by decide : 0 < 2)).le _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (cst_pos (by decide)).le (norm_nonneg _)) hv n

theorem fixed_poly (s : Fin n) : Poly (fixed s) := by
  refine ((block_poly 0 Laws.linear_poly).pow 2).mul (block_poly 1 ?_)
  exact (Contour.Poly.const _).mul (Laws.linear_poly.sub ((Contour.Poly.coord _).div_const _))

theorem colour_poly (χ : Coloring n) : Poly (colour χ) := by
  unfold colour tr blocks
  apply Contour.Poly.sum
  intro i _
  apply Contour.Poly.sum
  intro j _
  exact (((Contour.Poly.coord _).mul (Contour.Poly.coord _)).mul (Contour.Poly.coord _)).div_const _

def mainPower (s : Fin n) (χ : Coloring n) (m : ℕ) (z : ℂ) (v : PairVec n) :=
  (fixed s v + z * (colour χ v - fixed s v))^m * Laws.linear (blocks v 1)^m

theorem main_poly (s : Fin n) (χ : Coloring n) (m : ℕ) (z : ℂ) :
    Poly (mainPower s χ m z) :=
  (((fixed_poly s).add ((Contour.Poly.const z).mul ((colour_poly χ).sub
    (fixed_poly s)))).pow m).mul ((block_poly 1 Laws.linear_poly).pow m)

theorem power_eq {m : ℕ} (hm : n = 2*m) (s : Fin n) (χ : Coloring n) (z : ℂ)
    (v : PairVec n) :
    amplified (mainPower s χ m z) v = fourth s χ z v ^ m := by
  have hc : cst 2 = 2 := by norm_num [cst, Real.sq_sqrt]
  rw [amplified,mainPower,fourth,hc,Complex.ofReal_ofNat]
  conv_lhs => arg 1; rw [hm,pow_mul]
  rw [mul_pow,mul_pow]
  ring

end Circle

end

end RainbowMatchings
