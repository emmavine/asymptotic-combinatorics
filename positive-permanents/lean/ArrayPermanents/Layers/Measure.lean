module

public import ArrayPermanents.Layers.Energy

@[expose] public section

/-! A uniform row estimate, with an extra saving for pairs. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox SteinerMatchings Real Bundles Multi

namespace Layers

variable {d n : ℕ} {w : Weights d n} {u : Bundle d n} {s : Finset (Fin d)}

theorem square_mean (hw : Polystochastic w) (hd : 0 < d) (hn : 0 < n)
    (f : Cell d n → ℝ) :
    (∑ x, prob w x * f x)^2 ≤ ∑ x, prob w x * (f x)^2 := by
  let m := ∑ x, prob w x * f x
  have he (x : Cell d n) :
      0 ≤ prob w x * f x ^ 2 - 2*m*(prob w x * f x) + m^2*prob w x := by
    convert mul_nonneg (hw.prob_nonneg x) (sq_nonneg (f x-m)) using 1
    ring
  have hh := sum_nonneg (s := univ) (fun x _ => he x)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hw.total hd hn] at hh
  unfold m at hh
  linarith

theorem sup_two (hf : Frame w (lift u)) (p : Coord d n) : ‖lift u p‖ ≤ 2 := by
  refine (hf.sup p).trans ?_
  rw [div_le_iff₀ (by linarith [hf.large])]
  linarith [hf.large]

theorem portion_bound (hf : Frame w (lift u)) (s : Finset (Fin d)) (x : Cell d n) :
    ‖portion u s x‖ ≤ 2^d := by
  rw [portion,norm_prod]
  refine (prod_le_prod₀ (s := s) (fun _ _ => norm_nonneg _)
    (fun i _ => sup_two hf (i,x i))).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ (by norm_num) ((card_le_univ _).trans_eq (Fintype.card_fin _))

def coeff (w : Weights d n) (u : Bundle d n) (s : Finset (Fin d)) (x : Cell d n) : ℂ :=
  (prob w x:ℂ) * if s = univ then 1 else change u s x

theorem coeff_le (hw : Polystochastic w) (hf : Frame w (lift u))
    (s : Finset (Fin d)) (x : Cell d n) :
    ‖coeff w u s x‖ ≤ Tagged.bound d * prob w x := by
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.prob_nonneg x),
    mul_comm]
  apply mul_le_mul_of_nonneg_right _ (hw.prob_nonneg x)
  split
  · rw [norm_one,Tagged.bound]
    exact one_le_pow₀ (by norm_num)
  · refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj,Tagged.bound,pow_succ,mul_two]
    exact add_le_add (portion_bound hf _ _) (portion_bound hf _ _)

theorem row (hw : Polystochastic w) (hf : Frame w (lift u)) (hd : 4 ≤ d)
    {H : ℝ} (hh : (H^6)^2 * (2*(1-level w (lift u))) ≤ 1) (s : Finset (Fin d)) :
    Tagged.Row w H s (fun x => ‖coeff w u s x‖) where
  nonneg _ := norm_nonneg _
  upper x := coeff_le hw hf s x
  small hs := by
    have hu : s ≠ univ := by
      intro he
      simp only [he,card_univ,Fintype.card_fin] at hs
      omega
    simp only [coeff,if_neg hu,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hw.prob_nonneg _)]
    have hx := square_mean hw (by omega) hf.size (fun x => ‖change u s x‖)
    rw [energy hw hf hu (card_pos.mp (by omega))] at hx
    rw [mul_comm,← sq_le_sq₀ (mul_nonneg (by positivity)
      (sum_nonneg fun x _ => mul_nonneg (hw.prob_nonneg _) (norm_nonneg _)))
      zero_le_one,one_pow,mul_pow]
    exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans hh

end Layers

end

end ArrayPermanents
