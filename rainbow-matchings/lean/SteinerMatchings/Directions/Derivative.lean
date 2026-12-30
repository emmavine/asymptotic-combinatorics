module

public import SteinerMatchings.Directions.Comparison

@[expose] public section

/-! Derivatives of the symmetric form and the normalization. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws

namespace Directions

variable {d n r : ℕ} {u v z : Vec (Fin n)} {ε b : ℝ}
variable {w : Table d n}

theorem interchange (hw : Laws.Symmetric w) (i j : Fin d) (u v : Vec (Fin n)) :
    atPlace w i u v = atPlace w j u v := by
  let σ := Equiv.swap i j
  have he : Function.update (fun _ => v) j u ∘ σ = Function.update (fun _ => v) i u := by
    funext k
    by_cases h : k = i
    · simp [σ,h]
    have hn : σ k ≠ j := fun r => h (σ.injective (r.trans (Equiv.swap_apply_left i j).symm))
    simp [Function.update_of_ne h,Function.update_of_ne hn]
  rw [atPlace,atPlace,← he,hw.permute]

theorem atPlace_sum (w : Table d n) (i : Fin d) (u v : Vec (Fin n)) :
    atPlace w i u v = ∑ x, coefficient w x * ((∏ j ∈ univ.erase i, v (x j)) * u (x i)) := by
  rw [atPlace,evaluate]
  refine sum_congr rfl ?_
  intro x _
  rw [← prod_erase_mul _ _ (mem_univ i),Function.update_self]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem atPlace_mul (w : Table d n) (i : Fin d) (c : ℂ) (u v : Vec (Fin n)) :
    atPlace w i (c • u) v = c * atPlace w i u v := by
  simp only [atPlace_sum,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem form_deriv (hw : Laws.Symmetric w) (i : Fin d) (u v : Vec (Fin n)) :
    HasDerivAt (fun t : ℂ => Laws.form w (v+t • u)) ((d:ℂ)*atPlace w i u v) 0 := by
  have hc (x : Word d n) (j : Fin d) :
      HasDerivAt (fun t : ℂ => (v+t • u) (x j)) (u (x j)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).mul_const (u (x j))).const_add (v (x j)))
  have hp (x : Word d n) := (HasDerivAt.fun_finsetProd (u := univ)
    (fun j _ => hc x j)).const_mul (coefficient w x)
  refine (HasDerivAt.fun_sum (u := univ) (fun x _ => hp x)).congr_deriv ?_
  simp only [zero_smul,add_zero,smul_eq_mul,mul_sum]
  rw [sum_comm]
  have he (j : Fin d) :
      (∑ x, coefficient w x * ((∏ l ∈ univ.erase j, v (x l))*u (x j))) =
        atPlace w i u v := by rw [← atPlace_sum,interchange hw j i]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem real_deriv (hw : Laws.Symmetric w) (i : Fin d) (u v : Vec (Fin n)) :
    HasDerivAt (fun t : ℝ => value w (v+(t:ℂ) • u)) ((d:ℝ)*(atPlace w i u v).re) 0 := by
  have he : HasDerivAt (fun t : ℂ => Laws.form w (v+t • u))
      ((d:ℂ)*atPlace w i u v) ((0:ℝ):ℂ) := by simpa using form_deriv hw i u v
  simpa [value,Complex.mul_re] using he.real_of_complex

theorem energy_deriv (u v : Vec (Fin n)) :
    HasDerivAt (fun t : ℝ => energy (v+(t:ℂ) • u)) (2*(herm v u).re) 0 := by
  have hc (i : Fin n) : HasDerivAt (fun t : ℝ => (v+(t:ℂ) • u) i) (u i) 0 := by
    have hh : HasDerivAt (fun t : ℂ => v i + t*u i) (u i) ((0:ℝ):ℂ) := by
      simpa using (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const (u i)).const_add (v i))
    exact hh.comp_ofReal
  refine (HasDerivAt.fun_sum (u := univ) (fun i _ => (hc i).norm_sq)).congr_deriv ?_
  simp only [Complex.ofReal_zero,zero_smul,add_zero,herm,Complex.re_sum,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  change 2 * (u i * conj (v i)).re = _
  rw [mul_comm (u i)]

end Directions

end

end SteinerMatchings
