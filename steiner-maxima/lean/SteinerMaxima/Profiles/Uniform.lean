module

public import SteinerMaxima.Profiles.Contribution
public import SteinerMatchings.Saturation.Amplitude

@[expose] public section

/-! A uniform bound on the boundary term after at most eight deletions. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open SteinerMatchings.Laws SteinerMatchings.Directions SteinerMatchings.Saturation
open SteinerMatchings.Signs (av av_mono av_mul av_add av_const av_sub)
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d k : ℕ} {E : System n} {v u : Vec (Fin n)} {w : Table d n} {ε ξ δ γ τ : ℝ}

theorem deleted_product (hv : energy v = 1) (H : Finset (Fin n)) :
    ‖∏ i ∈ Hᶜ, conj (Directions.scaled v i)‖ ≤ Real.exp (H.card/2) := by
  have ha : ∑ i ∈ Hᶜ, amplitude v i ^ 2 ≤ (n:ℝ) := by
    rw [← sum_amplitude_sq hv]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hc : ((Hᶜ).card:ℝ) + H.card = n := by
    exact_mod_cast (card_compl_add_card H).trans (Fintype.card_fin n)
  have hs : ∑ i ∈ Hᶜ, (amplitude v i - 1) ≤ H.card / 2 := by
    have hh := sum_le_sum (s := Hᶜ) fun i _ =>
      (show 2*(amplitude v i-1) ≤ amplitude v i ^ 2 - 1 by nlinarith [sq_nonneg (amplitude v i-1)])
    rw [← mul_sum,sum_sub_distrib (f := fun i => amplitude v i ^ 2),sum_const,nsmul_eq_mul] at hh
    linarith
  apply le_trans _ (Real.exp_le_exp.mpr hs)
  rw [Real.exp_sum,norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [Complex.norm_conj]
  change amplitude v i ≤ _
  linarith [Real.add_one_le_exp (amplitude v i-1)]

theorem exp_six : Real.exp 6 ≤ 729 := by
  have hh := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  exact hh

theorem uniform_score (hd : 3 ≤ d) (hu : d ≤ 4) (hn : 0 < n) (hw : Balanced w)
    (hv : Peak w ε v) (he : ε ≤ 1/100) {H : Finset (Fin n)} (hH : H.card ≤ 8) (k : ℕ) :
    |score w H k v| ≤ 729 := by
  have hb : 0 ≤ value w v := by linarith [hv.high]
  have hx : value w v ^ k ≤ 1 := pow_le_one₀ hb (peak_value hd hn hw hv)
  have hz : |(∏ i ∈ Hᶜ, conj (Directions.scaled v i)).re| ≤ Real.exp (H.card/2) :=
    (Complex.abs_re_le_norm _).trans (deleted_product hv.unit H)
  rw [score_eq,abs_mul,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hb _))]
  apply (mul_le_mul (mul_le_of_le_one_right (Real.exp_pos _).le hx) hz (abs_nonneg _)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by
    linarith [(beta_bounds hd hu).2,show (H.card:ℝ) ≤ 8 by exact_mod_cast hH])).trans exp_six

theorem empty_net (w : Table d n) (ε : ℝ) : Net w ε ∅ := by
  constructor <;> simp

end

end SteinerMaxima.Profiles
