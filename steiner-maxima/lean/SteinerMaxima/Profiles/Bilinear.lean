module

public import SteinerMaxima.Profiles.Stationary

@[expose] public section

/-! Bounding the stationary amplitude when the tail has two entries. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions SteinerMatchings.Saturation
open SteinerMatchings.Signs (av av_mono av_mul av_add av_const av_sub)
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {E : System n} {v u : Vec (Fin n)} {w : Table d n} {ε ξ δ γ τ : ℝ}

theorem marginal_energy {w : Table 2 n} (hw : Balanced w) (hv : energy v = 1) (j : Fin 2) :
    ∑ y, w y * amplitude v (y j)^2 = (n:ℝ)^2 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, j ≠ i := by fin_cases j <;> first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩
  rw [hw.ignore i (fun y => amplitude v (y j)^2)
    (fun y t => by rw [Function.update_of_ne hi]),Laws.sum_cons]
  rw [sq (n:ℝ)]
  fin_cases j
  · simp only [show (⟨0,by decide⟩ : Fin 2) = 0 by rfl,cons_zero,sum_const,card_univ,
      card_word,pow_one,nsmul_eq_mul,← mul_sum,sum_amplitude_sq hv]
  · have he (i : Fin n) (y : Word 1 n) : Laws.cons i y 1 = y 0 := cons_succ i y 0
    simp only [show (⟨1,by decide⟩ : Fin 2) = 1 by rfl,he]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Laws.sum_cons]
    simp [sum_amplitude_sq hv]

theorem bilinear (hn : 0 < n) {w : Table 2 n} (hw : Balanced w) (hv : energy v = 1) :
    ‖Laws.form w v‖ ≤ 1 := by
  rw [form_moment hn,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [moment]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ y, (w y * amplitude v (y 0)^2 + w y * amplitude v (y 1)^2) := by
      apply sum_le_sum
      intro y _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.nonneg _),
        Fin.prod_univ_two,norm_mul]
      change 2 * (w y * (amplitude v (y 0)*amplitude v (y 1))) ≤ _
      linarith [mul_nonneg (hw.nonneg y) (sq_nonneg (amplitude v (y 0)-amplitude v (y 1)))]
    _ = _ := by rw [sum_add_distrib,marginal_energy hw hv,marginal_energy hw hv,two_mul]

/-- The three-place version of the pointwise saturation bound. -/
theorem amplitude_two (hd : 3 ≤ d) (hn : 0 < n) (hw : Balanced w)
    (hv : Peak w (1/4) v) (x : Fin n) : amplitude v x ≤ 2 := by
  rcases hd.eq_or_lt with rfl|hu
  · have he := hv.stationary 0 (spike x)
    rw [spike_evaluation hn,spike_herm] at he
    have hh := bilinear hn (hw.tail x) hv.unit
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj] at hh
    have ha := (mul_le_mul_of_nonneg_right (le_abs_self _) (amplitude_nonneg v x)).trans hh
    nlinarith [mul_le_mul_of_nonneg_right hv.high (amplitude_nonneg v x)]
  · exact peak_two hu hn hw hv x

end

end SteinerMaxima.Profiles
