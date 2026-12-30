module

public import NearTransversals.PhaseDegree
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section

/-! The two Gaussian integrals used to read the square-free coefficient. -/

namespace NearTransversals

open MeasureTheory Finset
open scoped ComplexConjugate Real

noncomputable section

def monomialKernel (d : ℕ) (z : ℂ) := z^d * conj z * Complex.exp (-(z*conj z))

theorem square_integral :
    (∫ z : ℂ, ‖z‖^2 * Real.exp (-(‖z‖^2))) = Real.pi := by
  have he := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2)
    (by norm_num) (by norm_num)
  rw [show ((2:ℝ)+2)/2 = (1:ℕ)+1 by norm_num,Real.Gamma_nat_eq_factorial] at he
  norm_num [Real.rpow_two] at he
  exact he

theorem kernel_one : (∫ z : ℂ, monomialKernel 1 z) = (Real.pi:ℂ) := by
  have he (z : ℂ) : monomialKernel 1 z = ((‖z‖^2 * Real.exp (-(‖z‖^2)):ℝ):ℂ) := by
    rw [monomialKernel,pow_one,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_exp,
      Complex.ofReal_neg,Complex.ofReal_pow]
  simp only [he]
  rw [integral_complex_ofReal,square_integral]

theorem root_volume {r : ℕ} (hr : r ≠ 0) {t : ℂ} (ht : t^r = 1) :
    Measure.map (fun x : ℂ => t*x) volume = volume := by
  let T := (t • (1 : Module.End ℂ ℂ)).restrictScalars ℝ
  have he (m : ℕ) (z : ℂ) : (T^m) z = t^m*z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply,ih,pow_succ',mul_assoc]
      rfl
  refine finite_order_volume volume (T := T) hr ?_
  apply LinearMap.ext
  intro z
  rw [he,ht,one_mul]
  rfl

theorem kernel_zero {d : ℕ} (hd : d ≠ 1) : (∫ z, monomialKernel d z) = 0 := by
  let r := max d 1 + 1
  have hr : r ≠ 0 := Nat.succ_ne_zero _
  let t := Complex.exp (2 * Real.pi * Complex.I / r)
  have ht : IsPrimitiveRoot t r := Complex.isPrimitiveRoot_exp r hr
  have hn := ht.norm'_eq_one hr
  have hu : t*conj t = 1 := by rw [Complex.mul_conj',hn,Complex.ofReal_one,one_pow]
  have hm := root_volume hr ht.pow_eq_one
  have he := integral_map (μ := volume) (φ := fun z : ℂ => t*z)
    (by fun_prop) (f := monomialKernel d)
    ((show Continuous (monomialKernel d) by unfold monomialKernel; fun_prop).aestronglyMeasurable)
  have hs : (fun z => monomialKernel d (t*z)) = fun z => t^d*conj t * monomialKernel d z := by
    funext z
    rw [monomialKernel,monomialKernel,mul_pow,map_mul,mul_mul_mul_comm t z,hu,one_mul]
    ring
  rw [hm,hs,integral_const_mul] at he
  by_contra hh
  have hp := mul_right_cancel₀ hh ((one_mul _).trans he)
  have hc : t^d = t^1 := by
    rw [pow_one]
    have h' := congrArg (· * t) hp
    simpa only [one_mul,mul_assoc,Complex.conj_mul',hn,Complex.ofReal_one,one_pow,
      mul_one] using h'.symm
  exact hd (ht.pow_inj (Nat.lt_succ_of_le (le_max_left _ _))
    (Nat.lt_succ_of_le (le_max_right _ _)) hc)

theorem kernel_integral (d : ℕ) :
    (∫ z, monomialKernel d z) = if d = 1 then (Real.pi:ℂ) else 0 := by
  split
  · subst d; exact kernel_one
  · exact kernel_zero ‹_›

end

end NearTransversals
