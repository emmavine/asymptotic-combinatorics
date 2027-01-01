module

public import DesignCount.Fourier

@[expose] public section

/-!
# The Gaussian factor and the range of the index

The Gaussian factor of the statement is the mass of all peaks of the integrand, normalised
(`gaussFactor_eq`). The precise count contains the existence of designs (`existence_of_main`).
-/

namespace DesignCount

open Finset MeasureTheory Filter Topology

noncomputable section

variable {t q n lam : ℕ}

/-- The number of points of the torus where the integrand has absolute value one. -/
def kernelSize (t q n : ℕ) : ℝ :=
  ∏ i ∈ range (t + 1), ((q - i).choose (t - i) : ℝ) ^ mult n i

/-- The mass of the Gaussian kernel with matrix `v Aᵀ A`. -/
def gaussMass (t q n lam : ℕ) : ℝ :=
  (2 * Real.pi) ^ ((n.choose t : ℝ) / 2) /
    Real.sqrt (variance t q n lam ^ n.choose t *
      ((incidence t q n).transpose * incidence t q n).det)

theorem variance_pos (h₀ : 0 < lam) (h₁ : lam < topIndex t q n) : 0 < variance t q n lam := by
  have hd : (0 : ℝ) < topIndex t q n := by exact_mod_cast h₀.trans h₁
  refine mul_pos (div_pos (by exact_mod_cast h₀) hd) ?_
  rw [sub_pos, density, div_lt_one hd]
  exact_mod_cast h₁

/-- The Gaussian factor of the statement is the mass of all peaks, normalised. -/
theorem gaussFactor_eq (htq : t < q) (hn : 2 * q ≤ n) (h₀ : 0 < lam)
    (h₁ : lam < topIndex t q n) :
    gaussFactor t q n lam * (2 * Real.pi) ^ n.choose t =
      Real.exp (n.choose q * Real.binEntropy (density t q n lam)) *
        (kernelSize t q n * gaussMass t q n lam) := by
  have hv := variance_pos h₀ h₁
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hx : ∀ i ∈ range (t + 1), (0 : ℝ) < (q - i).choose (t - i) := fun i hi => by
    have := mem_range.mp hi
    exact_mod_cast Nat.choose_pos (by omega)
  have hy : ∀ i ∈ range (t + 1), (0 : ℝ) < (n - t - i).choose (q - t) := fun i hi => by
    have := mem_range.mp hi
    exact_mod_cast Nat.choose_pos (by omega)
  have hdet : ((incidence t q n).transpose * incidence t q n).det =
      kernelSize t q n * ∏ i ∈ range (t + 1), ((n - t - i).choose (q - t) : ℝ) ^ mult n i := by
    rw [det_gram htq hn, kernelSize, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => mul_pow _ _ _
  set X := kernelSize t q n with hX
  set Y := ∏ i ∈ range (t + 1), ((n - t - i).choose (q - t) : ℝ) ^ mult n i with hY
  have hXp : 0 < X := prod_pos fun i hi => pow_pos (hx i hi) _
  have hYp : 0 < Y := prod_pos fun i hi => pow_pos (hy i hi) _
  have hprod : ∏ i ∈ range (t + 1),
      (((q - i).choose (t - i) : ℝ) / ((n - t - i).choose (q - t) : ℝ)) ^ ((mult n i : ℝ) / 2) =
      (X / Y) ^ (1 / 2 : ℝ) := by
    rw [hX, hY, kernelSize, ← prod_div_distrib, ← Real.finsetProd_rpow _ _ fun i hi =>
      (div_pos (pow_pos (hx i hi) _) (pow_pos (hy i hi) _)).le]
    refine prod_congr rfl fun i hi => ?_
    rw [← div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos (hx i hi) (hy i hi)).le]
    congr 1
    ring
  rw [gaussFactor, hprod, gaussMass, hdet, Real.sqrt_eq_rpow]
  set N := n.choose t with hN
  have e₁ : (2 * Real.pi * variance t q n lam) ^ (-(N : ℝ) / 2) =
      (2 * Real.pi) ^ (-(N : ℝ) / 2) * (variance t q n lam ^ N) ^ (-(1 / 2) : ℝ) := by
    rw [Real.mul_rpow hπ.le hv.le, ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    congr 2
    ring
  have e₂ : (2 * Real.pi) ^ (-(N : ℝ) / 2) * (2 * Real.pi) ^ N =
      (2 * Real.pi) ^ ((N : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hπ]
    congr 1
    ring
  have hvN : 0 < variance t q n lam ^ N := pow_pos hv _
  have e₃ : X * (X * Y) ^ (-(1 / 2) : ℝ) = (X / Y) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow hXp.le hYp.le, Real.div_rpow hXp.le hYp.le, ← mul_assoc]
    nth_rw 1 [← Real.rpow_one X]
    rw [← Real.rpow_add hXp, Real.rpow_neg hYp.le, ← div_eq_mul_inv]
    norm_num
  rw [e₁, div_eq_mul_inv ((2 * Real.pi) ^ ((N : ℝ) / 2)), ← Real.rpow_neg (by positivity),
    Real.mul_rpow hvN.le (by positivity), ← e₂, ← e₃]
  ring

/-- Both conditions on the index give `0 < lam < d`. -/
theorem index_range {α : ℝ} (hn : 1 ≤ n) (h₀ : (n : ℝ) ^ α ≤ lam)
    (h₁ : (n : ℝ) ^ α ≤ (topIndex t q n : ℝ) - lam) : 0 < lam ∧ lam < topIndex t q n := by
  have hp : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  constructor
  · exact_mod_cast hp.trans_le h₀
  · have : (lam : ℝ) < topIndex t q n := by linarith
    exact_mod_cast this

/-- The precise count contains the existence of designs. -/
theorem existence_of_main (h : MainTheorem) : ExistenceTheorem := by
  intro t q ht htq α hα hα'
  obtain ⟨J, hJ⟩ := exists_nat_gt ((1 + t : ℝ) / α)
  obtain ⟨C, n₀, h⟩ := h t q ht htq α hα hα' 1 one_pos J hJ
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt |C|
  refine ⟨max n₀ (n₁ + 1), fun n hn lam hdiv h₀ h₁ => ?_⟩
  have key := h n ((le_max_left _ _).trans hn) lam hdiv h₀ h₁
  have hn' : n₁ + 1 ≤ n := (le_max_right _ _).trans hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_pos _).trans_le hn'
  have hlt : C * (n : ℝ) ^ (-(1 : ℝ)) < 1 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_one hnp]
    have : (n₁ : ℝ) < n := by exact_mod_cast hn'
    linarith [le_abs_self C]
  have hpos : count t q n lam ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_one] at key
    linarith
  obtain ⟨F⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hpos)
  exact ⟨F.1, F.2⟩

end

end DesignCount
