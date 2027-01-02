module

public import Duplex.Pairs.Product
public import Duplex.Pairs.Factor

@[expose] public section

/-!
# The resummation for products of series in separate variables
-/

namespace Duplex.Pairs
open Finset
open scoped BigOperators Classical

noncomputable section
variable {σ A : Type} [Fintype σ] [CommRing A] [Algebra ℚ A] {N : ℕ}

/-- A linear form in the kernel contributes nothing. -/
lemma level_linear (B : Matrix σ σ A) (hB : B.IsSymm) (u : σ → A) (hu : B.mulVec u = 0) (q : ℕ) (f : MvPolynomial σ A) :
    level B q ((∑ v, MvPolynomial.C (u v) * MvPolynomial.X v) * f) = 0 := by
  rw [sum_mul, map_sum]
  simp only [MvPolynomial.C_mul', smul_mul_assoc, map_smul, smul_eq_mul]
  rcases q with _ | q
  · exact sum_eq_zero fun v _ => by rw [level_zero_X, mul_zero]
  · simp only [level_X B hB, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    have e : ∑ v, B j v * u v = 0 := congrFun hu j
    calc ∑ v, u v * (B v j * level B q (MvPolynomial.pderiv j f)) =
        (∑ v, B j v * u v) * level B q (MvPolynomial.pderiv j f) := by
          rw [sum_mul]; exact sum_congr rfl fun v _ => by rw [hB.apply]; ring
      _ = 0 := by rw [e, zero_mul]

/-- The exponent can be changed by a linear form in the kernel. -/
theorem level_shift (B : Matrix σ σ A) (hB : B.IsSymm) (u : σ → A) (hu : B.mulVec u = 0) (c : σ → PowerSeries A) {h : ℕ}
    (hN : 2 * h ≤ N) : level B h (prodPoly N fun v => expo (u v) * c v) = level B h (prodPoly N c) := by
  have a : Agree N (linearExp N u * prodPoly N c) (prodPoly N fun v => expo (u v) * c v) :=
    ((linearExp_agree N u).mul fun _ _ => rfl).trans (prodPoly_mul _ _)
  rw [← a.level B hB hN, linearExp, sum_range_succ', invFac_zero, map_one, pow_zero, mul_one, add_mul, one_mul, map_add,
    sum_mul, map_sum, sum_eq_zero fun k _ => ?_, zero_add]
  rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul, pow_succ', mul_assoc, level_linear B hB u hu, smul_zero]

/-- The Gaussian factor in each variable replaces `B τ` by its resolvent. -/
theorem level_gauss (B : Matrix σ σ A) (hB : B.IsSymm) (c : σ → PowerSeries A) {h : ℕ} (hN : 2 * h ≤ N) :
    level B h (prodPoly N fun v => gauss A * c v) =
      PowerSeries.coeff h (factor B * pairings (resolvent B) (MvPolynomial.map PowerSeries.C (prodPoly N c))) := by
  have g : Agree N (damp N) (prodPoly N fun _ : σ => gauss A) := by
    intro s hs
    rw [damp_agree N s (by omega), coeff_prodPoly _ _ (by omega), coeff_prodPoly _ _ hs]
  have a : Agree N (damp N * prodPoly N c) (prodPoly N fun v => gauss A * c v) :=
    (g.mul fun _ _ => rfl).trans (prodPoly_mul _ _)
  rw [← a.level B hB hN, coeff_value' B hB _ (by omega : h ≤ N), value_eq B hB]

lemma expo_mul (u v : A) : expo u * expo v = expo (u + v) := by
  have e (u : A) : expo u = PowerSeries.rescale u (PowerSeries.exp A) := by
    ext k
    rw [expo, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, invFac, mul_comm]
  rw [e, e, e, PowerSeries.exp_mul_exp_eq_exp_add]

end

end Duplex.Pairs
