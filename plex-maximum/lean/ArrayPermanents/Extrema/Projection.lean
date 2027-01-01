module

public import ArrayPermanents.Extrema.Structure

@[expose] public section

/-! Projection onto a character tuple. Adapted from PerfectCovers.LocalLaw.Projection. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

namespace Local

variable {w : Weights d n} {U v : Point d n} {C : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G} {χ : AddChar G ℂ}

def mean (U v : Point d n) (i : Fin d) : ℂ :=
  (∑ x, conj (U (i,x))*v (i,x)) / (n:ℂ)

def ratio (U v : Point d n) (p : Coord d n) : ℂ :=
  conj (U p)*v p / mean U v p.1 - 1

def error (U v : Point d n) (p : Coord d n) : ℂ := 1 - mean U v p.1 * U p * conj (v p)

def main (U v : Point d n) (t : ℝ) : ℂ := (t:ℂ) * ∏ i, mean U v i


structure Input (w : Weights d n) (U v : Point d n) (C : ℝ) : Prop where
  degree : 3 ≤ d
  valid : Polystochastic w
  cap : 1 ≤ C
  large : 2*C < n
  peak : Frame w U
  circle : flat v
  rays : Rays C U v

theorem mean_mul (hn : 0 < n) (U v : Point d n) (i : Fin d) :
    (n:ℂ)*mean U v i = ∑ x, conj (U (i,x))*v (i,x) :=
  mul_div_cancel₀ _ (by exact_mod_cast hn.ne')

namespace Input

variable (h : Input w U v C)
include h

theorem projection (i : Fin d) (c : ℂ) :
    ∑ x, ‖c * U (i,x) - v (i,x)‖^2 =
      n*(1-‖mean U v i‖^2) + n*‖c - mean U v i‖^2 := by
  have he : ∑ x, (conj (c * U (i,x))*v (i,x)).re =
      n*(conj c * mean U v i).re := by
    simp only [← Complex.re_sum, map_mul, mul_assoc, ← mul_sum, ← mean_mul h.peak.size]
    rw [mul_left_comm, Complex.mul_re,Complex.natCast_re,Complex.natCast_im]
    ring
  have hu (x : Fin n) : ‖v (i,x)‖ = 1 := h.circle _
  simp only [sq_difference,sum_sub_distrib,sum_add_distrib,he,norm_mul,mul_pow,
    ← mul_sum,h.peak.square,hu,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem projected_bound (i : Fin d) : (n:ℝ)*(1-‖mean U v i‖^2) ≤ C := by
  obtain ⟨c,hc,he⟩ := h.rays i
  have hh (x : Fin n) : ‖conj c * U (i,x) - v (i,x)‖ = ‖U (i,x)-c*v (i,x)‖ := by
    conv_rhs => rw [← one_mul ‖_ - _‖,← hc,← Complex.norm_conj c,← norm_mul]
    rw [mul_sub,← mul_assoc,Complex.conj_mul',hc,Complex.ofReal_one,one_pow,one_mul]
  have hg := h.projection i (conj c)
  simp only [hh] at hg
  exact (le_add_of_nonneg_right (by positivity)).trans (hg.symm.le.trans he)

theorem mean_lower (i : Fin d) : (1:ℝ)/2 < ‖mean U v i‖ := by
  have hh : (1:ℝ)/2 < ‖mean U v i‖^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg n)
    linarith [h.projected_bound i,h.large]
  nlinarith [norm_nonneg (mean U v i)]

theorem mean_ne (i : Fin d) : mean U v i ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [h.mean_lower i])

theorem square_sum (i : Fin d) :
    ∑ x, ‖error U v (i,x)‖^2 = (n:ℝ)*(1-‖mean U v i‖^2) := by
  have he (x : Fin n) :
      ‖error U v (i,x)‖ = ‖mean U v i * U (i,x) - v (i,x)‖ := by
    have hu : v (i,x) * conj (v (i,x)) = 1 := by rw [Complex.mul_conj',h.circle]; simp
    rw [error,← hu,← sub_mul,norm_mul,Complex.norm_conj,h.circle,mul_one,norm_sub_rev]
  simp only [he]
  simpa only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,add_zero] using h.projection i (mean U v i)

theorem squares (i : Fin d) : ∑ x, ‖error U v (i,x)‖^2 ≤ C :=
  (h.square_sum i).trans_le (h.projected_bound i)

theorem sum_error (i : Fin d) : ∑ x, error U v (i,x) = (↑(∑ x, ‖error U v (i,x)‖^2):ℂ) := by
  have he : ∑ x, U (i,x)*conj (v (i,x)) = n*conj (mean U v i) := by
    simpa only [map_mul,map_sum,map_natCast,starRingEnd_self_apply] using
      (congrArg (starRingEnd ℂ) (mean_mul h.peak.size U v i)).symm
  rw [h.square_sum]
  simp only [error, sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,mul_assoc,← mul_sum,he]
  rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_one,← Complex.mul_conj']
  ring

theorem bias (i : Fin d) : ‖∑ x, error U v (i,x)‖ ≤ C := by
  rw [h.sum_error,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact h.squares i

theorem centered (i : Fin d) : ∑ x, ratio U v (i,x) = 0 := by
  have he := h.mean_ne i
  simp only [ratio,sum_sub_distrib,← sum_div,← mean_mul h.peak.size,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [mul_div_cancel_right₀ _ he,sub_self]

theorem total_zero : ∑ w, ratio U v w = 0 := by
  rw [Fintype.sum_prod_type]
  exact sum_eq_zero fun i _ => h.centered i

theorem ratio_le (w : Coord d n) : ‖1+ratio U v w‖ ≤ 4 := by
  have hb : ‖U w‖ ≤ 2 :=
    frame_sup h.peak w
  rw [ratio,add_sub_cancel, norm_div,norm_mul,Complex.norm_conj,h.circle,mul_one]
  rw [div_le_iff₀ (norm_pos_iff.mpr (h.mean_ne w.1))]
  linarith [h.mean_lower w.1]

theorem mean_le (i : Fin d) : ‖mean U v i‖ ≤ 1 := by
  have hh : 0 ≤ (n:ℝ)*(1-‖mean U v i‖^2) := by
    rw [← h.square_sum]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hn := h.peak.size
  have ht := nonneg_of_mul_nonneg_right hh (by positivity : 0 < (n:ℝ))
  nlinarith [norm_nonneg (mean U v i)]

theorem error_sup (p : Coord d n) : ‖1-error U v p‖ ≤ 2 := by
  rw [error,sub_sub_cancel,norm_mul,Complex.norm_conj,h.circle,mul_one,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.mean_le _)).trans (frame_sup h.peak p)

end Input

end Local

end

end ArrayPermanents.Extrema
