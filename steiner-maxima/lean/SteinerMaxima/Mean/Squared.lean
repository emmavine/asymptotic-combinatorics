module

public import SteinerMaxima.Mean.Hit

@[expose] public section

/-! The complex square of the cubic kernel is close in total variation to the law. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace Mean

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {W : Weights n} {e c τ : ℝ} {H : Site n}

lemma Law.square_part (h : Law W e) (hn : 0 < n) :
    ∑ p, ‖((n:ℂ) * (val W p : ℂ))^2 - (val W p : ℂ)‖ ≤ 5/(n:ℝ) := by
  have he (p : Tri n) :
      ‖((n:ℂ) * (val W p : ℂ))^2 - (val W p : ℂ)‖ ≤
        val W p * (2/n) + val W p * hit ∅ p := by
    have hu := h.pos p
    have hv := h.full p
    rw [show ((n:ℂ) * (val W p : ℂ))^2 - (val W p : ℂ) =
        -((val W p * (1-(n:ℝ)^2*val W p) : ℝ) : ℂ) by push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hu (sub_nonneg.mpr hv)), ← mul_add]
    by_cases hz : val W p = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_left _ hu
    by_cases ha : apart p
    · simpa [hit,ha] using h.genuine p ha hz
    simp only [hit, ha, false_and, if_false]
    linarith only [mul_nonneg (sq_nonneg (n:ℝ)) hu, show (0:ℝ) ≤ 2/n by positivity]
  refine (sum_le_sum (s:=univ) (fun p _ => he p)).trans ?_
  rw [sum_add_distrib, ← sum_mul, h.unit]
  have ha := mul_le_of_le_one_left (show 0 ≤ (2:ℝ)/n by positivity) h.small
  exact (add_le_add ha (h.hit_empty hn)).trans (le_of_eq (by ring))

lemma kernel_mass (h : Mass t) (hn : 0 < n) :
    ∑ p, ‖ker t p‖ ≤ (n:ℝ)*100000 := by
  simp only [ker,Fintype.sum_prod_type]
  have hl (x : Fin n) : ∑ y, ∑ z, ‖three t x y z‖ ≤ 100000 := by
    refine le_trans (sum_le_sum (s:=univ) (fun y _ => (pair_parts h x y).2.1)) ?_
    simp [mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity),hn.ne']
  simpa using sum_le_sum (s:=univ) (fun x _ => hl x)

lemma Match.square (h : Match W e u t τ) (hm : Mass t) (hn : 0 < n) :
    ∑ p, ‖(ker t p)^2 - (val W p : ℂ)‖ ≤ 10^10/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hi (p : Tri n) :
      ‖(ker t p)^2 - (val W p : ℂ)‖ ≤
        10000/(n:ℝ)^2 * (‖ker t p‖ + n * val W p) +
        ‖((n:ℂ) * (val W p : ℂ))^2 - (val W p : ℂ)‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ le_rfl)
    rw [sq_sub_sq, norm_mul, mul_comm ‖_+_‖]
    refine mul_le_mul (h.close p) ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.pos p)]
  refine (sum_le_sum (s:=univ) (fun p _ => hi p)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, h.unit]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (kernel_mass hm hn)
    (mul_le_of_le_one_right hn'.le h.small)) (by positivity))
      (h.toLaw.square_part hn)).trans ?_
  field_simp
  norm_num

end Mean

end

end SteinerMaxima
