module

public import NearTransversals.FiniteEquation

@[expose] public section

/-! Evaluation of the principal sum by a bounded integrating factor. -/

namespace NearTransversals.Reveal

open Finset
open scoped BigOperators Classical

noncomputable section

def multiplier (x y t : ℝ) : ℂ :=
  Real.exp (x*(1-t)-y/2*(1-t^2))

theorem multiplier_deriv (x y t : ℝ) :
    HasDerivAt (multiplier x y) (multiplier x y t * (-(x:ℂ)+(y:ℂ)*t)) t := by
  have ht := hasDerivAt_id' t
  have hd : HasDerivAt (fun t : ℝ => x*(1-t)-y/2*(1-t^2)) (-x+y*t) t := by
    convert ((ht.const_sub 1).const_mul x).sub
      (((ht.fun_pow 2).const_sub 1).const_mul (y/2)) using 1
    norm_num
    ring
  unfold multiplier
  simpa only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_neg] using
    hd.exp.ofReal_comp

theorem multiplier_bound {x y t : ℝ} (hx : 0 ≤ x) (hu : x ≤ 6) (hy : 0 ≤ y)
    (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖multiplier x y t‖ ≤ Real.exp 6 := by
  rw [multiplier,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (sub_le_self _ (mul_nonneg (by positivity)
    (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2.le)))).trans
      ((mul_le_of_le_one_right hx (sub_le_self _ ht.1)).trans hu)

variable {k n : ℕ} {x y a b : ℝ} {q : ℕ → ℂ}
variable {L : Type*} [Fintype L] [DecidableEq L] {μ : Finset L → ℝ}

theorem adjusted_deriv (h0 : q 0 = 1) (h1 : q 1 = (x:ℂ)) (hk : q (k+1) = 0)
    (hu : q (k+2) = 0) (t : ℝ) (y : ℝ) :
    HasDerivAt (fun t => multiplier x y t * series q k t)
      (multiplier x y t * remainder x y q k t) t := by
  rw [← finite_equation h0 h1 hk hu]
  convert (multiplier_deriv x y t).mul (series_deriv hk t) using 1
  ring

theorem SupportLaw.remainder_bound (h : SupportLaw n a b μ) (hk : k ≤ n)
    {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) :
    ‖remainder (linearRate n k a) (quadraticRate n k b) (coeff μ k) k t‖ ≤
      4104*envelope/n := by
  have hp := envelope_pos
  refine (norm_sum_le _ _).trans ?_
  have he := mul_le_mul_of_nonneg_left (weighted_geometric (k+1))
    (show (0:ℝ) ≤ 684*envelope/n by positivity)
  rw [mul_sum] at he
  refine le_trans (sum_le_sum fun j _ => ?_) (he.trans_eq (by ring))
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1 ht.2.le)).trans
    (h.defect_bound hk j)

def equationCost := 4104 * envelope * Real.exp 6

theorem SupportLaw.solution (h : SupportLaw n a b μ) (hk : k ≤ n) :
    ‖(∑ j ∈ range (k+1), coeff μ k j) -
       (Real.exp (linearRate n k a - quadraticRate n k b / 2):ℂ)‖ ≤ equationCost/n := by
  let x := linearRate n k a
  let y := quadraticRate n k b
  let q := coeff μ k
  have hd (t : ℝ) : HasDerivAt (fun t => multiplier x y t * series q k t)
      (multiplier x y t * remainder x y q k t) t :=
    adjusted_deriv (coeff_zero μ k) (h.coeff_one k) (coeff_vanish μ (by omega))
      (coeff_vanish μ (by omega)) t y
  have hb (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      ‖multiplier x y t * remainder x y q k t‖ ≤ equationCost/n := by
    obtain ⟨hl,hu,hy,_⟩ := h.rates hk
    rw [norm_mul]
    exact (mul_le_mul (multiplier_bound hl hu hy ht) (h.remainder_bound hk ht)
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by unfold equationCost; ring)
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hb
  simpa [multiplier,series_one,series_zero,x,y,q,coeff_zero] using he

end

end NearTransversals.Reveal
