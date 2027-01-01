module

public import BlockLaws.Model.Scale
public import BlockLaws.Transform.Statement
public import BlockLaws.Model.Target
public import BlockLaws.Gaussian.Conclusion

@[expose] public section

namespace BlockLaws.Transform

open Finset

variable {n D i j k : ℕ}

noncomputable section

open Gaussian Model MeasureTheory

variable {ι : Type} [Fintype ι] {r : Colour k → ℝ} {M : Matrix ι ι ℝ}
  {F : Fin n → Colour k → ι → ℝ} {w t y : ι → ℝ}

theorem total_dot (w : ι → ℝ) (F : Fin n → Colour k → ι → ℝ) (Z : Paint n k) :
    w ⬝ᵥ total F Z = ∑ z, w ⬝ᵥ F z (Z z) := by
  rw [← dotProduct_sum]
  congr 1
  ext a
  simp [total]

theorem raw_sum :
    raw r F w t =
      ∑ Z : Paint n k, (iid r Z : ℂ) * Complex.exp
       (((w ⬝ᵥ total F Z : ℝ) : ℂ) + ((t ⬝ᵥ total F Z : ℝ) : ℂ) * Complex.I) := by
  unfold raw
  rw [Fintype.prod_sum (κ := fun _ => Colour k)]
  refine sum_congr rfl fun Z _ => ?_
  simp only [prod_mul_distrib,iid,Complex.ofReal_prod,← Complex.exp_sum,
    sum_add_distrib,← sum_mul,← Complex.ofReal_sum,total_dot]

theorem raw_zero :
    raw r F w 0 = (avg (iid r) (fun Z : Paint n k => Real.exp (w ⬝ᵥ total F Z)) : ℂ) := by
  rw [raw_sum]
  simp [avg,Complex.ofReal_exp]

theorem kernel_sum :
    kernel M r F w t =
    ∑ Z : Paint n k,
      ((iid r Z * Real.exp (w ⬝ᵥ total F Z - q M w / 2) : ℝ) : ℂ) *
      Complex.exp (((t ⬝ᵥ (total F Z - M.mulVec w) : ℝ) : ℂ) * Complex.I) := by
  rw [kernel,raw_sum,mul_sum]
  refine sum_congr rfl fun Z _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_exp,mul_left_comm,mul_assoc,
    ← Complex.exp_add,← Complex.exp_add]
  push_cast
  rw [dotProduct_sub,Complex.ofReal_sub]
  congr 2
  ring

theorem kernel_continuous (M : Matrix ι ι ℝ) (r : Colour k → ℝ)
    (F : Fin n → Colour k → ι → ℝ) (w : ι → ℝ) :
    Continuous (kernel M r F w) := by
  change Continuous (fun t => kernel M r F w t)
  simp_rw [kernel_sum]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.dotProduct continuous_const)).mul
        continuous_const))

theorem kernel_norm :
    ‖kernel M r F w t‖ = Real.exp (-q M w / 2) * ‖raw r F w t‖ := by
  rw [kernel, norm_mul,Complex.norm_exp]
  simp

theorem kernel_zero (hr : IsLaw r) :
    ‖kernel M r F w 0‖ =
      avg (iid r) (fun Z : Paint n k => Real.exp (w ⬝ᵥ total F Z - q M w / 2)) := by
  have hp : 0 ≤ avg (iid r) (fun Z : Paint n k => Real.exp (w ⬝ᵥ total F Z)) :=
    sum_nonneg fun Z _ => mul_nonneg (hr.samples.1 Z) (Real.exp_pos _).le
  rw [kernel_norm,raw_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,avg,mul_sum,avg]
  refine sum_congr rfl fun Z _ => ?_
  rw [mul_left_comm,← Real.exp_add,sub_eq_add_neg,neg_div,add_comm]

end
end BlockLaws.Transform
