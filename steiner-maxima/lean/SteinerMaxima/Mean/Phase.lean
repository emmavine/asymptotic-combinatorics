module

public import SteinerMaxima.Mean.Squared

@[expose] public section

/-! Weighted phase errors for a nearly stationary direction. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Shift Tensor Prices Equations Fixed Pinned

namespace Mean

variable {n : ℕ}
variable {u : Phase n} {t : Table n} {W : Weights n} {e c τ : ℝ} {H : Site n}

lemma norm_phase (hu : ∀ i, ‖u i‖ ≤ 2) (p : Tri n) : ‖phase3 u p‖ ≤ 8 := by
  simp only [phase3, norm_mul]
  exact (mul_le_mul (mul_le_mul (hu _) (hu _) (norm_nonneg _) (by norm_num))
    (hu _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma sub_one (z : ℂ) : ‖z-1‖^2 = ‖z‖^2 + 1 - 2*z.re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

lemma prod_sq (hu : ∀ i, ‖u i‖ ≤ 2) (p : Tri n) :
    ‖phase3 u p‖^2 ≤
      1 + 16 * (|delta u p.1| + |delta u p.2.1| + |delta u p.2.2|) := by
  obtain ⟨x,y,z⟩ := p
  have hd (i : Fin n) : ‖u i‖^2 ≤ (4:ℝ) := by nlinarith [hu i,norm_nonneg (u i)]
  have he (i : Fin n) : ‖u i‖^2 - 1 ≤ |delta u i| := by
    unfold delta; linarith only [neg_le_abs (1 - ‖u i‖^2)]
  have hk : ‖u y‖^2 * ‖u z‖^2 ≤ 16 :=
    (mul_le_mul (hd y) (hd z) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  simp only [phase3,norm_mul, mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (he x) (mul_nonneg (sq_nonneg ‖u y‖) (sq_nonneg ‖u z‖)),
    mul_le_mul_of_nonneg_left hk (abs_nonneg (delta u x)),
    mul_le_mul_of_nonneg_right (he y) (sq_nonneg ‖u z‖),
    mul_le_mul_of_nonneg_left (hd z) (abs_nonneg (delta u y)), he z,
    abs_nonneg (delta u y), abs_nonneg (delta u z)]

lemma Match.distance (h : Match W e u t τ) (hm : Control u t τ) (hn : 0 < n) :
    ∑ p, val W p * ‖phase3 u p - 1‖^2 ≤ 482*τ := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hu := h.positions (fun i => |delta u i|) (fun _ => abs_nonneg _)
  have he := (div_le_div_of_nonneg_right hm.total hn'.le).trans (le_of_eq
    (by field_simp : 10*(n:ℝ)*τ / n = 10*τ))
  have hz : ∑ p, val W p * (phase3 u p).re = e*(1-τ) := by
    simpa [Complex.re_sum] using congrArg Complex.re h.scalar
  have hw : ∑ p, val W p * ‖phase3 u p‖^2 ≤ e + 480*τ := by
    refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (prod_sq hm.bounded p) (h.pos p)).trans ?_
    simp only [mul_add,mul_one,mul_left_comm (val W _) (16:ℝ),sum_add_distrib,← mul_sum,h.unit]
    simp only [mul_add,sum_add_distrib] at hu
    linarith only [hu,he]
  simp only [sub_one, mul_sub, mul_add, mul_one, mul_left_comm (val W _) (2:ℝ), sum_sub_distrib,
    sum_add_distrib, ← mul_sum,h.unit,hz]
  linarith only [hw, mul_le_of_le_one_left hm.pos h.small]

lemma Match.conjugate (h : Match W e u t τ) (hm : Control u t τ) (hn : 0 < n) :
    ∑ p, val W p * ‖phase3 u p - conj (phase3 u p)‖ ≤ 50*Real.sqrt τ := by
  have ha := sum_mul_sq_le_sq_mul_sq univ (fun p => Real.sqrt (val W p))
    (fun p => Real.sqrt (val W p) * ‖phase3 u p - 1‖)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (h.pos _), h.unit] at ha
  have hb : ∑ p, val W p * ‖phase3 u p - 1‖ ≤ 25*Real.sqrt τ := by
    apply le_of_sq_le_sq _ (by positivity)
    have hc : 0 ≤ ∑ p, val W p * ‖phase3 u p - 1‖^2 :=
      sum_nonneg fun p _ => mul_nonneg (h.pos p) (sq_nonneg _)
    rw [mul_pow, Real.sq_sqrt hm.pos]
    exact ha.trans ((mul_le_of_le_one_left hc h.small).trans
      ((h.distance hm hn).trans (by linarith only [hm.pos])))
  have hd (z : ℂ) : ‖z-conj z‖ ≤ 2*‖z-1‖ := by
    have hh : ‖1-conj z‖ = ‖z-1‖ := by
      rw [norm_sub_rev]
      simpa using Complex.norm_conj (z-1)
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (by rw [hh])
  refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hd _) (h.pos p)).trans ?_
  simp only [mul_left_comm (val W _) (2:ℝ), ← mul_sum]
  linarith only [hb]

end Mean

end

end SteinerMaxima
