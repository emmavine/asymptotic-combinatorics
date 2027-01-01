module

public import ArrayPermanents.Extrema.Coefficients

@[expose] public section

/-! Parseval bounds and integer rounding of label histograms. -/

namespace ArrayPermanents.Extrema

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ}

variable {w : Weights d n} {A B : Finset (Point d n)} {C M D : ℝ} {m : ℕ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Labels d n G}
  {p : AddChar G ℂ → Point d n}

open PerfectCovers.Rigidity (series series_norm)

def discrepancy (a : Labels d n G) (m : ℕ) (i : Fin d) : ℝ :=
  ∑ y, |(fibre a i y:ℝ) - m|

def NearlyRegular (a : Labels d n G) (m : ℕ) (D : ℝ) : Prop :=
  ∀ i, discrepancy a m i ≤ D

theorem fibre_total (a : Labels d n G) (i : Fin d) :
    ∑ y, (fibre a i y:ℝ) = n := by
  simpa using (fibre_sum a i (fun _ => (1:ℝ))).symm

theorem coeff_series (a : Labels d n G) (i : Fin d) (χ : AddChar G ℂ) :
    series (fun y => (fibre a i y:ℝ)) χ = coeff a χ i := by
  simpa [series,coeff] using (fibre_sum a i χ).symm

theorem coeff_variance (a : Labels d n G) (i : Fin d)
    (hc : ∀ χ ≠ (0 : AddChar G ℂ), ‖coeff a χ i‖ ≤ M) :
    ∑ y, ((fibre a i y:ℝ) - (n:ℝ)/Fintype.card G)^2 ≤ M^2 := by
  let f (y : G) := (fibre a i y:ℝ) - (n:ℝ)/Fintype.card G
  have he (χ : AddChar G ℂ) : ‖series f χ‖ ≤ M ∨ series f χ = 0 := by
    by_cases hz : χ = 0
    · right
      rw [hz]
      have hsum : ∑ y, f y = 0 := by
        unfold f
        rw [sum_sub_distrib,fibre_total,sum_const,card_univ,nsmul_eq_mul,
          mul_div_cancel₀ _ (by positivity),sub_self]
      simp only [series,AddChar.zero_apply,mul_one,← Complex.ofReal_sum,hsum,Complex.ofReal_zero]
    left
    have hc' := hc χ hz
    rw [← coeff_series] at hc'
    have hh := AddChar.sum_eq_zero_iff_ne_zero.mpr hz
    simpa only [series,f,Complex.ofReal_sub,sub_mul,sum_sub_distrib,← mul_sum,hh,mul_zero,
      sub_zero] using hc'
  change ∑ y, f y ^ 2 ≤ M^2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card G:ℝ))
  rw [← series_norm]
  calc
    _ ≤ ∑ _χ : AddChar G ℂ, M^2 := by
      refine sum_le_sum fun χ _ => ?_
      rcases he χ with h | h
      · exact pow_le_pow_left₀ (norm_nonneg _) h _
      rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    _ = _ := by simp [AddChar.card_eq]

theorem integer_gap (x y : ℕ) : |(x:ℝ)-y| ≤ ((x:ℝ)-y)^2 := by
  rcases lt_trichotomy x y with h | h | h
  · have hh : (x:ℝ)+1 ≤ y := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith : (x:ℝ)-y ≤ 0)]
    nlinarith
  · simp [h]
  · have hh : (y:ℝ)+1 ≤ x := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x-(y:ℝ))]
    nlinarith

theorem round_histogram (hd : 0 < d)
    (hc : ∀ χ ≠ (0 : AddChar G ℂ), ∀ i, ‖coeff a χ i‖ ≤ M) :
    ∃ m : ℕ, NearlyRegular a m (4*M^2) := by
  let i₀ : Fin d := ⟨0,hd⟩
  let t := (n:ℝ)/Fintype.card G
  obtain ⟨y,_,hy⟩ := exists_min_image univ (fun y => ((fibre a i₀ y:ℝ)-t)^2) univ_nonempty
  let m := fibre a i₀ y
  have hm : ∑ _ : G, ((m:ℝ)-t)^2 ≤ M^2 :=
    (sum_le_sum fun y hy' => hy _ hy').trans (coeff_variance a i₀ (fun χ h => hc χ h i₀))
  refine ⟨m,fun i => ?_⟩
  have hi := coeff_variance a i (fun χ h => hc χ h i)
  calc
    _ ≤ ∑ y, 2 * (((fibre a i y:ℝ)-t)^2 + ((m:ℝ)-t)^2) := by
      refine sum_le_sum fun y _ => (integer_gap _ _).trans ?_
      nlinarith [sq_nonneg ((fibre a i y:ℝ) + m - 2*t)]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      unfold t at *
      linarith

theorem NearlyRegular.order (ha : NearlyRegular a m D) (hd : 0 < d) :
    |(n:ℝ) - m * (Fintype.card G:ℝ)| ≤ D := by
  let i : Fin d := ⟨0,hd⟩
  have he : ∑ y, ((fibre a i y:ℝ) - m) = (n:ℝ) - m * (Fintype.card G:ℝ) := by
    rw [sum_sub_distrib,fibre_total,sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rw [← he]
  exact (abs_sum_le_sum_abs _ _).trans (ha i)

theorem NearlyRegular.multiplicity (ha : NearlyRegular a m D) (i : Fin d) (y : G) :
    |(fibre a i y:ℝ) - m| ≤ D :=
  (single_le_sum (f:=fun y => |(fibre a i y:ℝ) - m|) (fun _ _ => abs_nonneg _)
    (mem_univ y)).trans (ha i)

theorem NearlyRegular.small (ha : NearlyRegular a m D) (hD : D < 1) : Regular a m := by
  intro i y
  obtain ⟨ha',hb'⟩ := abs_lt.mp ((ha.multiplicity i y).trans_lt hD)
  have hu : fibre a i y < m+1 := by exact_mod_cast (show (fibre a i y:ℝ) < m+1 by linarith)
  have hl : m < fibre a i y + 1 := by exact_mod_cast (show (m:ℝ) < fibre a i y + 1 by linarith)
  omega

theorem NearlyRegular.coefficient (ha : NearlyRegular a m D)
    {χ : AddChar G ℂ} (hχ : χ ≠ 0) (i : Fin d) :
    ‖coeff a χ i‖ ≤ D := by
  have he : coeff a χ i = ∑ y, (((fibre a i y:ℝ)-m:ℝ):ℂ) * χ y := by
    rw [← coeff_series]
    simp only [series,Complex.ofReal_sub,sub_mul,sum_sub_distrib,← mul_sum,
      AddChar.sum_eq_zero_iff_ne_zero.mpr hχ,mul_zero,sub_zero]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simpa only [discrepancy,norm_mul,Complex.norm_real,Real.norm_eq_abs,χ.norm_apply,mul_one]
    using ha i

theorem initial_histogram (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (hn' : 4*M < n) (hA : Family w C A) (hr : Reading w A B M a p) :
    ∃ m : ℕ, NearlyRegular a m (4*(4*M)^2) := by
  refine round_histogram (by omega) (fun χ hχ i => ?_)
  exact (coeff_bound hd hn hw (coeff_small (by omega) hn' hA hr hχ) i).trans
    (by linarith [hr.bad])

theorem sharpen_histogram (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    (ha : NearlyRegular a m D) (hD : D ≤ (n:ℝ)/2) (hq : D < Fintype.card G)
    (hs : cost w a ≤ 1/16) :
    Regular a m := by
  obtain ⟨k,hk⟩ := round_histogram (a:=a) (M:=1/4) (by omega) (fun χ hχ i =>
    (coeff_bound hd hn hw (fun j => (ha.coefficient hχ j).trans hD) i).trans (by linarith))
  have hr := hk.small (by norm_num)
  have ho := ha.order (by omega)
  have he : (n:ℝ) = (k:ℝ)*Fintype.card G := by exact_mod_cast hr.order (by omega)
  have hp : (0:ℝ) < n := by positivity
  have hm : k = m := by
    by_contra hb
    rcases lt_or_gt_of_ne hb with h | h
    · have h' : (k:ℝ)+1 ≤ m := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (Fintype.card G) : (0:ℝ) ≤ _)
      linarith [(abs_le.mp ho).1]
    have h' : (m:ℝ)+1 ≤ k := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (Fintype.card G) : (0:ℝ) ≤ _)
    linarith [(abs_le.mp ho).2]
  rwa [← hm]

end

end ArrayPermanents.Extrema
