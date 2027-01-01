module

public import ArrayPermanents.Frames.Bounds

@[expose] public section

/-! Stationary frames in mean-square normalization, including zero amplitudes. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

theorem Winner.loss (hu : Winner w ε u) (h : Polystochastic w) (hn : 0 < n)
    (hd : 3 ≤ d) (he : small ε) (i : Fin d) :
    ∑ t, |‖lift u (i,t)‖^2 - 1| ≤ 8*n*(1-‖form w u‖) := by
  let l := ‖form w u‖
  have hl : 3/4 ≤ l := (hu.peak (by omega) hn).lower he
  have hp : 0 < l := by linarith
  have hm : l ≤ 1 := hu.good.1.le h hd hn
  have hs (t : Fin n) : ‖lift u (i,t)‖^2 ≤ 1+4*(1-l) := by
    have hc : l * ‖lift u (i,t)‖ ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (hu.sup h hn hd he (i,t))
    have hh := pow_le_pow_left₀ (mul_nonneg hp.le (norm_nonneg _)) hc 2
    rw [mul_pow,one_pow] at hh
    have hq : 1/2 ≤ l^2 := by nlinarith
    refine (mul_le_mul_iff_right₀ (pow_pos hp 2)).mp (hh.trans ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hq),sq_nonneg (1-l)]
  have hx (t : Fin n) : |‖lift u (i,t)‖^2 - 1| ≤ (8*(1-l)+1) - ‖lift u (i,t)‖^2 := by
    rw [abs_le]
    constructor <;> linarith [hs t]
  refine (sum_le_sum (s := univ) (fun t _ => hx t)).trans_eq ?_
  rw [sum_sub_distrib,lift_square hu.good.1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold l
  ring

theorem level_lift (hd : 0 < d) (hn : 0 < n) (w : Weights d n) (u : Bundle d n) :
    level w (lift u) = ‖form w u‖ := by rw [level,← form_eq hd hn]

theorem Winner.frame (hu : Winner w ε u) (h : Polystochastic w) (hn : 0 < n)
    (hd : 3 ≤ d) (he : small ε) : ArrayPermanents.Frame w (lift u) := by
  have ht := level_lift (by omega) hn w u
  refine ⟨hn,lift_square hu.good.1,?_,?_,?_,?_,?_,?_⟩
  · rw [ht]
    exact (hu.peak (by omega) hn).lower he
  · rw [ht]
    exact hu.good.1.le h hd hn
  · rw [ht,← form_eq (by omega) hn]
    exact hu.real
  · rw [ht]
    exact hu.sup h hn hd he
  · rw [ht]
    exact hu.loss h hn hd he
  · rw [ht]
    exact hu.coord (by omega) hn

theorem unit.product (hu : unit u) : (∏ p, ‖lift u p‖^2) ≤ 1 := by
  have hs : (∑ p, (‖lift u p‖^2 - 1)) = 0 := by
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun i _ => by
      rw [sum_sub_distrib,lift_square hu]
      simp
  calc
    _ ≤ ∏ p, Real.exp (‖lift u p‖^2-1) := by
      refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p _ => ?_
      linarith only [Real.add_one_le_exp (‖lift u p‖^2-1)]
    _ = _ := by rw [← Real.exp_sum,hs,Real.exp_zero]

theorem unit.mass (hu : unit u) (h : Polystochastic w) (hd : 3 ≤ d) (hn : 0 < n) :
    ‖weight w (lift u)‖ ≤ 1 := by
  rw [weight,norm_mul,norm_pow,level_lift (by omega) hn,Complex.norm_real,
    Real.norm_eq_abs,abs_norm,norm_prod]
  simp only [Complex.norm_conj]
  apply mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hu.le h hd hn))
    (prod_nonneg fun _ _ => norm_nonneg _)
  rw [← sq_le_sq₀ (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one,one_pow,← prod_pow]
  exact hu.product

end Bundles

end

end ArrayPermanents
