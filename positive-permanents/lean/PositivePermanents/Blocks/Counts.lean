module

public import PositivePermanents.Blocks.Bias
public import PositivePermanents.Blocks.Truncation

@[expose] public section

/-! Pointwise control of the average counts and exact correction in the aperiodic group. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open PerfectCovers.Rigidity (series mass)

variable {G : Type} [AddCommGroup G] [Fintype G]
  {d n Q L : ℕ} {a : Labels d n G} {w : Weights d n} {F E : Finset (Coord d n)}
  {α τ D : ℝ} {S : Finset G}

theorem series_uniform {f : G → ℝ} {u : ℝ} (hf : ∀ χ, ‖series f χ‖ ≤ u) (y : G) :
    |f y| ≤ u := by
  have he (χ : AddChar G ℂ) : ‖conj (χ y)*series f χ‖ ≤ u := by
    rw [norm_mul,Complex.norm_conj,χ.norm_apply,one_mul]
    exact hf χ
  rw [← mass_series f,mass,abs_div,abs_of_pos (by positivity : 0 < (Fintype.card G:ℝ)),
    div_le_iff₀ (by positivity)]
  exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
    ((sum_le_sum (fun χ _ => he χ)).trans_eq (by simp [AddChar.card_eq,mul_comm])))

theorem count_uniform {p : Fin n → G → ℝ} {u : ℝ} (hp : ∀ t, Sampling univ (p t))
    (hu : 0 ≤ u) (hc : ∀ χ ≠ (0 : AddChar G ℂ), ‖∑ t, series (p t) χ‖ ≤ u) (y : G) :
    |(∑ t, p t y) - (n:ℝ)/Fintype.card G| ≤ u := by
  let f (z : G) := (∑ t, p t z) - (n:ℝ)/Fintype.card G
  refine series_uniform (f:=f) ?_ y
  intro χ
  by_cases hχ : χ = 0
  · have he : ∑ z, f z = 0 := by
      unfold f
      rw [sum_sub_distrib,sum_comm,sum_const,card_univ,nsmul_eq_mul,
        mul_div_cancel₀ _ (by positivity)]
      simp [(hp _).total]
    simpa only [hχ,series,AddChar.zero_apply,mul_one,← Complex.ofReal_sum,he,
      Complex.ofReal_zero,norm_zero] using hu
  have he : series f χ = ∑ t, series (p t) χ := by
    simp only [series,f,Complex.ofReal_sub,Complex.ofReal_sum,sub_mul,sum_sub_distrib,
      sum_mul,← mul_sum,AddChar.sum_eq_zero_iff_ne_zero.mpr hχ,mul_zero,sub_zero]
    rw [sum_comm]
  rw [he]
  exact hc χ hχ

def errorNumerator (L : ℕ) (D : ℝ) := D^2 + 2*(L:ℝ)^2 + 2*L*D

theorem error_mono {l : ℕ} (h : l ≤ L) (hD : 0 ≤ D) :
    errorNumerator l D ≤ errorNumerator L D := by
  have hh : (l:ℝ) ≤ L := by exact_mod_cast h
  unfold errorNumerator
  gcongr

theorem Selection.accurate (hs : Selection w a F S Q L τ)
    (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (hq : Fintype.card G ≤ Q) (ht : Cut Q L α τ)
    (hD : 0 ≤ D) (hDn : D ≤ n) (hc : ∀ χ ≠ (0 : AddChar G ℂ), ∀ j, ‖coeff a χ j‖ ≤ D)
    (he : errorNumerator L D / n < 1 / (2*Q:ℝ)) : Accurate w a F Q L τ := by
  intro i y
  let u := errorNumerator L D / n + 6*(Q:ℝ)*(Q*τ)
  have hu : 0 ≤ u := by
    have := ht.positive
    unfold u errorNumerator
    positivity
  have hh (χ : AddChar G ℂ) (hχ : χ ≠ 0) :
      ‖∑ t, series (replacement w a F (i,t)) χ‖ ≤ u := by
    refine (replacement_bias hd (by omega) hw hD hDn (hc χ hχ) F i).trans ?_
    exact add_le_add (div_le_div_of_nonneg_right (error_mono hs.size hD) (by positivity))
      (by linarith only [hs.small])
  have hl := count_uniform (fun t => replacement_sample hd hn hw a F (i,t)) hu hh y
  have hp := one_div_le_one_div_of_le (by positivity : 0 < (Fintype.card G:ℝ))
    (by exact_mod_cast hq : (Fintype.card G:ℝ) ≤ Q)
  have hq' := ht.pos
  have heq : 1 / (2*Q:ℝ) + 1 / (2*Q:ℝ) = 1 / (Q:ℝ) := by field_simp; ring
  unfold u at hl
  linarith only [hl,hp,heq,he,ht.budget]

theorem balance_of_gap (hd : 3 ≤ d) (hn : 2 ≤ n) (hw : Polystochastic w)
    (hg : Fintype.card G ≤ Q) (ht : Cut Q L α τ) (hQ : Q ≤ L)
    (hm : 2*((d+1:ℝ)*cost w a) + Q ≤ (L:ℝ)) (hτ : 1/(n:ℝ) ≤ τ)
    (hD : 0 ≤ D) (hDn : D ≤ n) (hc : ∀ χ ≠ (0 : AddChar G ℂ), ∀ j, ‖coeff a χ j‖ ≤ D)
    (he : errorNumerator L D / n < 1 / (2*Q:ℝ))
    (hp : ∀ m : ℕ, n = Fintype.card G * m → Even d ∨ Odd (Fintype.card G) ∨ Even m)
    (hs : Gap L α τ (totalLaw w a E) S) : balance a ∈ S := by
  obtain ⟨F,hF⟩ := select_letters hd hn hw hg ht hQ hm hτ hs
  exact hF.correct hd hn hw hg ht (hF.accurate hd hn hw hg ht hD hDn hc he) hp

end

end PositivePermanents.Blocks
