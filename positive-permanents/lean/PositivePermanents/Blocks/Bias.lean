module

public import PositivePermanents.Blocks.Conditional
public import PositivePermanents.Blocks.Overlap

@[expose] public section

/-! Decomposition and Fourier control of the mean replacement counts. -/

namespace PositivePermanents.Blocks

open Finset ArrayPermanents ArrayPermanents.Extrema
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open PerfectCovers.Rigidity (series)

variable {G : Type} [AddCommGroup G] [Fintype G]
  {d n : ℕ} {a : Labels d n G} {w : Weights d n} {χ : AddChar G ℂ}
  {i : Fin d} {v : Coord d n} {D : ℝ}

def phaseError (w : Weights d n) (a : Labels d n G) (χ : AddChar G ℂ)
    (i : Fin d) (x : Cell d n) : ℂ :=
  (toss w x:ℂ) * (χ (a i (x i)) - correctedPhase a χ i x)

def starError (w : Weights d n) (a : Labels d n G) (χ : AddChar G ℂ)
    (i : Fin d) (v : Coord d n) : ℂ :=
  ∑ x ∈ star v, phaseError w a χ i x

theorem phaseError_bound (hw : Polystochastic w) (a : Labels d n G) (χ : AddChar G ℂ)
    (i : Fin d) (x : Cell d n) : ‖phaseError w a χ i x‖ ≤ 2*(toss w x * outside a x) := by
  by_cases hx : defect a x = 0
  · simp [hx,phaseError,correctedPhase,outside]
  rw [phaseError,correctedPhase,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (toss_nonneg hw x),outside,if_neg hx,mul_one,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (toss_nonneg hw x)
  exact (norm_sub_le _ _).trans_eq (by rw [χ.norm_apply,χ.norm_apply]; norm_num)

theorem starError_bound (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (hD : 0 ≤ D) (hDn : D ≤ n) (hc : ∀ j, ‖coeff a χ j‖ ≤ D) (hv : v.1 ≠ i) :
    ‖starError w a χ i v‖ ≤ 2*D/(n:ℝ) := by
  simp only [starError,phaseError,mul_sub,sum_sub_distrib]
  rw [toss_star_complex hd hn hw v hv (fun t => χ (a i t))]
  refine (norm_sub_le _ _).trans ?_
  have hu : ‖coeff a χ i / (n:ℂ)‖ ≤ D/(n:ℝ) := by
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hc i) (by positivity)
  exact (add_le_add hu (corrected_star_bound hd hn hw hD hDn hc hv)).trans_eq (by ring)

theorem replacement_coeff (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (a : Labels d n G) (F : Finset (Coord d n)) (χ : AddChar G ℂ)
    (i : Fin d) (t : Fin n) :
    series (replacement w a F (i,t)) χ =
      χ (a i t) - if (i,t) ∈ F then starError w a χ i (i,t) else 0 := by
  rw [replacement_series]
  by_cases ht : (i,t) ∈ F
  · rw [if_pos ht,if_pos ht]
    have he : starError w a χ i (i,t) = χ (a i t) -
        ∑ x ∈ star (i,t), (toss w x:ℂ) * χ (a i t - defect a x) := by
      have hh := star_total (by omega) hn hw (i,t)
      have hs : ∑ x ∈ star (i,t), (toss w x:ℂ) = 1 := by exact_mod_cast hh
      unfold starError phaseError correctedPhase
      conv_rhs => lhs; rw [← one_mul (χ (a i t)),← hs,sum_mul]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x hx => ?_
      have hx' : x i = t := (mem_star _ _).mp hx
      rw [hx',mul_sub]
    rw [he,sub_sub_cancel]
  simp [ht]

theorem replacement_decomposition (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (a : Labels d n G) (F : Finset (Coord d n)) (χ : AddChar G ℂ) (i : Fin d) :
    (∑ t, series (replacement w a F (i,t)) χ) =
      (∑ x, (toss w x:ℂ) * correctedPhase a χ i x) +
      ((∑ x, phaseError w a χ i x) - ∑ v ∈ F, starError w a χ i v) +
      ∑ v ∈ F, if v.1 = i then 0 else starError w a χ i v := by
  have he : ∑ x, phaseError w a χ i x = (∑ t, χ (a i t)) -
      ∑ x, (toss w x:ℂ) * correctedPhase a χ i x := by
    simp only [phaseError,mul_sub,sum_sub_distrib]
    rw [toss_complex (by omega) hn hw i (fun t => χ (a i t))]
  have hh : ∑ v ∈ F, starError w a χ i v =
      (∑ v ∈ F, if v.1 = i then starError w a χ i v else 0) +
      ∑ v ∈ F, if v.1 = i then 0 else starError w a χ i v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by split <;> simp
  simp only [replacement_coeff hd hn hw,sum_sub_distrib]
  rw [class_slice F i (starError w a χ i),he,hh]
  abel

theorem replacement_bias (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (hD : 0 ≤ D) (hDn : D ≤ n) (hc : ∀ j, ‖coeff a χ j‖ ≤ D)
    (F : Finset (Coord d n)) (i : Fin d) :
    ‖∑ t, series (replacement w a F (i,t)) χ‖ ≤
      (D^2+2*(F.card:ℝ)^2+2*F.card*D)/n + 2*residualCost w a F := by
  have he := remove_stars_bound hd hn hw a _ (phaseError_bound hw a χ i) F
  have hh : ‖∑ v ∈ F, if v.1 = i then 0 else starError w a χ i v‖ ≤
      F.card * (2*D/n) := by
    refine (norm_sum_le _ _).trans ?_
    have hu (v : Coord d n) :
        ‖if v.1 = i then 0 else starError w a χ i v‖ ≤ 2*D/(n:ℝ) := by
      split
      · rw [norm_zero]; positivity
      exact starError_bound hd hn hw hD hDn hc (by assumption)
    exact (sum_le_sum (fun v _ => hu v)).trans_eq (by rw [sum_const,nsmul_eq_mul])
  rw [replacement_decomposition hd hn hw]
  refine (norm_add_le _ _).trans (le_trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (corrected_bound hd hn hw hD hDn hc i) he)) hh) ?_)
  exact le_of_eq (by ring)

end

end PositivePermanents.Blocks
