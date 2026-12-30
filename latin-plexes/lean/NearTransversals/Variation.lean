module

public import NearTransversals.Stable
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! First variations of the real cubic and of the normalizing factor. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {u : Point n}

theorem changed_block (w : Array3 n) (u : Point n) (i : Fin 3) (d : Fin n → ℂ) :
    form w (replaceBlock u i d) =
      ∑ x, d x * form w (replaceBlock u i (Pi.single x 1)) := by
  have hn : i+1 ≠ i := by fin_cases i <;> decide
  have hp : i+2 ≠ i := by fin_cases i <;> decide
  rw [form_box,box_sum i]
  simp only [boxProd_put,replaceBlock,if_pos rfl,if_true,if_neg hn,if_neg hp,form_coord,contract,wheel,
    sum_div,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem form_deriv (w : Array3 n) (u d : Point n) :
    HasDerivAt (fun t : ℂ => form w (u + t • d))
      (∑ i, form w (replaceBlock u i (block d i))) 0 := by
  have hd (p : Coord n) : HasDerivAt (fun t : ℂ => (u + t • d) p) (d p) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (d p)).const_add (u p)
  rw [Fin.sum_univ_three]
  simp only [form,← sum_div,← add_div,← sum_add_distrib]
  simp only [sum_div]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun t _ => ?_
  have ht := (((((hd (0,i)).const_mul (w i j t:ℂ)).mul (hd (1,j))).mul (hd (2,t))).div_const
    (Real.sqrt n:ℂ))
  convert ht using 1
  norm_num [replaceBlock,block]
  ring

theorem real_deriv (w : Array3 n) (u d : Point n) :
    HasDerivAt (fun t : ℝ => (form w (u + t • d)).re)
      (∑ i, (form w (replaceBlock u i (block d i))).re) 0 := by
  have hh : HasDerivAt (fun t : ℂ => form w (u + t • d))
      (∑ i, form w (replaceBlock u i (block d i))) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact form_deriv _ _ _
  simpa only [Complex.re_sum,Complex.coe_smul] using hh.real_of_complex

theorem length_deriv (hu : UnitBlocks u) (d : Point n) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => lengths (u+t • d) i) (overlap u d i).re 0 := by
  let a := writeVec (block u i)
  let b := writeVec (block d i)
  have he : ‖a‖ = 1 := hu.block_norm i
  have hf : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  have hh := hf.norm_sq.sqrt (by simp [he])
  have hi : ∀ t : ℝ, ‖a + t • b‖ = lengths (u+t • d) i := by
    intro t
    rw [lengths,show block (u+t • d) i = block u i + t • block d i by rfl,map_add,map_smul]
  have hc : (∑ j, b j * conj (a j)) = overlap u d i := sum_congr rfl fun _ _ => mul_comm _ _
  simp only [sqrt_sq (norm_nonneg _),zero_smul,add_zero,inner_coord,hc,he,one_pow,sqrt_one,
    mul_one] at hh
  simp only [hi] at hh
  convert hh using 1
  ring

theorem volume_deriv (hu : UnitBlocks u) (d : Point n) :
    HasDerivAt (fun t : ℝ => volumeFactor (u+t • d)) (∑ i, (overlap u d i).re) 0 := by
  have hh := ((length_deriv hu d 0).fun_mul (length_deriv hu d 1)).fun_mul (length_deriv hu d 2)
  simpa only [volumeFactor,Fin.prod_univ_three,Fin.sum_univ_three,zero_smul,add_zero,
    lengths_one hu,mul_one,one_mul] using hh

end

end NearTransversals.Geometry
