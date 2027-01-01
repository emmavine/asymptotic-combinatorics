module

public import PerfectCovers.LocalLaw.Statement

@[expose] public section

/-! Projection on the three stationary directions and its exact quadratic cost. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

theorem projection_identity (x y : ℂ) : ‖x - y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*(conj x*y).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem mean_mul (hn : 0 < n) (U v : Point n) (i : Fin 3) :
    (n:ℂ)*mean U v i = ∑ x, conj (U (i,x))*v (i,x) :=
  mul_div_cancel₀ _ (by exact_mod_cast hn.ne')

namespace Input

variable (h : Input L U v C t)
include h

theorem projection (i : Fin 3) (c : ℂ) :
    ∑ x, ‖c * U (i,x) - v (i,x)‖^2 =
      n*(1-‖mean U v i‖^2) + n*‖c - mean U v i‖^2 := by
  have he : ∑ x, (conj (c * U (i,x))*v (i,x)).re =
      n*(conj c * mean U v i).re := by
    simp only [← Complex.re_sum, map_mul, mul_assoc, ← mul_sum, ← mean_mul h.peak.size]
    rw [mul_left_comm, Complex.mul_re,Complex.natCast_re,Complex.natCast_im]
    ring
  have hu (x : Fin n) : ‖v (i,x)‖ = 1 := h.circle _
  simp only [projection_identity,sum_sub_distrib,sum_add_distrib,he,norm_mul,mul_pow,
    ← mul_sum,h.peak.square,hu,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem projected_bound (i : Fin 3) : (n:ℝ)*(1-‖mean U v i‖^2) ≤ C := by
  obtain ⟨c,hc,he⟩ := h.rays i
  have hh (x : Fin n) : ‖conj c * U (i,x) - v (i,x)‖ = ‖U (i,x)-c*v (i,x)‖ := by
    conv_rhs => rw [← one_mul ‖_ - _‖,← hc,← Complex.norm_conj c,← norm_mul]
    rw [mul_sub,← mul_assoc,Complex.conj_mul',hc,Complex.ofReal_one,one_pow,one_mul]
  have hg := h.projection i (conj c)
  simp only [hh] at hg
  exact (le_add_of_nonneg_right (by positivity)).trans (hg.symm.le.trans he)

theorem mean_lower (i : Fin 3) : (1:ℝ)/2 < ‖mean U v i‖ := by
  have hh : (1:ℝ)/2 < ‖mean U v i‖^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg n)
    linarith [h.projected_bound i,h.large]
  nlinarith [norm_nonneg (mean U v i)]

theorem mean_ne (i : Fin 3) : mean U v i ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [h.mean_lower i])

theorem square_sum (i : Fin 3) :
    ∑ x, ‖error U v (i,x)‖^2 = (n:ℝ)*(1-‖mean U v i‖^2) := by
  have he (x : Fin n) :
      ‖error U v (i,x)‖ = ‖mean U v i * U (i,x) - v (i,x)‖ := by
    have hu : v (i,x) * conj (v (i,x)) = 1 := by rw [Complex.mul_conj',h.circle]; simp
    rw [error,← hu,← sub_mul,norm_mul,Complex.norm_conj,h.circle,mul_one,norm_sub_rev]
  simp only [he]
  simpa only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,add_zero] using h.projection i (mean U v i)

theorem squares (i : Fin 3) : ∑ x, ‖error U v (i,x)‖^2 ≤ C :=
  (h.square_sum i).trans_le (h.projected_bound i)

theorem sum_error (i : Fin 3) : ∑ x, error U v (i,x) = (↑(∑ x, ‖error U v (i,x)‖^2):ℂ) := by
  have he : ∑ x, U (i,x)*conj (v (i,x)) = n*conj (mean U v i) := by
    simpa only [map_mul,map_sum,map_natCast,starRingEnd_self_apply] using
      (congrArg (starRingEnd ℂ) (mean_mul h.peak.size U v i)).symm
  rw [h.square_sum]
  simp only [error, sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,mul_assoc,← mul_sum,he]
  rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_one,← Complex.mul_conj']
  ring

theorem bias (i : Fin 3) : ‖∑ x, error U v (i,x)‖ ≤ C := by
  rw [h.sum_error,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact h.squares i

theorem centered (i : Fin 3) : ∑ x, ratio U v (i,x) = 0 := by
  have he := h.mean_ne i
  simp only [ratio,sum_sub_distrib,← sum_div,← mean_mul h.peak.size,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [mul_div_cancel_right₀ _ he,sub_self]

theorem total_zero : ∑ w, ratio U v w = 0 := by
  rw [Fintype.sum_prod_type]
  exact sum_eq_zero fun i _ => h.centered i

theorem ratio_le (w : Coord n) : ‖1+ratio U v w‖ ≤ 4 := by
  have hb : ‖U w‖ ≤ 2 :=
    (h.peak.amplitude (graph_polystochastic h.latin) h.level w.1).bounded w.2
  rw [ratio,add_sub_cancel, norm_div,norm_mul,Complex.norm_conj,h.circle,mul_one]
  rw [div_le_iff₀ (norm_pos_iff.mpr (h.mean_ne w.1))]
  linarith [h.mean_lower w.1]

end Input

end Local

end

end PerfectCovers
