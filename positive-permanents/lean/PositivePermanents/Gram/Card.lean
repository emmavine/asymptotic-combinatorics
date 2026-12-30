module

public import PositivePermanents.Gram.Threshold
public import PositivePermanents.Gram.Tensor

@[expose] public section

/-! Only boundedly many almost maximal directions can see the same light mass. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents ArrayPermanents.Bundles

namespace Gram

variable {d n : ℕ} {w v : Weights d n} {u : Point d n} {A : Finset (Point d n)}
  {F D α t : ℝ} {Q : ℕ}

theorem monomial_le (hu : Frame w u) (ht : t < 1) (hl : 1-t ≤ level w u)
    (x : Cell d n) : ‖∏ i, u (i,x i)‖ ≤ (1/(1-t))^d := by
  rw [norm_prod]
  refine (prod_le_prod₀ (s:=univ) (fun _ _ => norm_nonneg _)
    (fun i _ => (hu.sup (i,x i)).trans (one_div_le_one_div_of_le (by linarith) hl))).trans_eq ?_
  simp

theorem retained_mass (hd : 0 < d) (hw : Polystochastic w) (hu : Frame w u)
    (hv : v ≤ w) (ht : t < 1) (hl : 1-t ≤ level w u) :
    1-t-(1-∑ x, prob v x)*(1/(1-t))^d ≤ (eval v u).re := by
  have he : (eval w u).re - (eval v u).re ≤
      ((∑ x, prob w x) - ∑ x, prob v x)*(1/(1-t))^d := by
    rw [eval,eval,← Complex.sub_re,← sum_sub_distrib,Complex.re_sum,← sum_sub_distrib,sum_mul]
    refine sum_le_sum fun x _ => ?_
    have hp : prob v x ≤ prob w x :=
      div_le_div_of_nonneg_right (hv x) (by positivity)
    rw [← sub_mul,← Complex.ofReal_sub,Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
      (monomial_le hu ht hl x)) (sub_nonneg.mpr hp)
  rw [hu.real,Complex.ofReal_re,hw.total hd hu.size] at he
  linarith

theorem retained_lower (hd : 0 < d) (hw : Polystochastic w) (hu : Frame w u)
    (hv : v ≤ w) (ht : 0 < t) (ht' : t < 1)
    (hα : 0 < α) (hb : α ≤ ∑ x, prob v x) (hk : n*(1-level w u) ≤ n*t) :
    (∑ x, prob v x) * slack d α t ≤ (eval v u).re := by
  have hl : 1-t ≤ level w u := by
    have := hu.size
    linarith [le_of_mul_le_mul_left hk (by positivity : 0 < (n:ℝ))]
  have hl' : 1 ≤ (1/(1-t))^d :=
    one_le_pow₀ ((one_le_div (by linarith : 0 < 1-t)).mpr (by linarith))
  refine le_trans ?_ (retained_mass hd hw hu hv ht' hl)
  let b := ∑ x, prob v x
  let R := (1/(1-t))^d
  have he : R-1+t ≤ b*((R-1+t)/α) := by
    rw [← mul_div_assoc,le_div_iff₀ hα,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (by unfold R; linarith)
  unfold slack
  change b*(1-(R-1+t)/α) ≤ 1-t-(1-b)*R
  have h : 0 ≤ b*(R-1) := mul_nonneg (hα.le.trans hb) (sub_nonneg.mpr hl')
  linarith only [h,he]

theorem few (hd : 0 < d) : Few d := by
  intro α D F Q hα hD hF hDQ
  obtain ⟨t,ht,ht',hs,he⟩ := choose_level hd hα hDQ F
  refine ⟨t,ht,?_⟩
  intro n hn w hw h A hA
  obtain ⟨v,_,hv,hb,hm⟩ := h
  have hp := hα.trans_le hb
  have hf : 0 ≤ F := by linarith
  have hr := rank_estimate hd hn hA ht.le v (mul_nonneg hp.le hs.le)
    (fun u hu => retained_lower hd hw (hA.frame _ (mem_filter.mp hu).1) hv
      ht ht' hα hb (mem_filter.mp hu).2)
  have hc := card_bound hp hD he (hr.trans (mul_le_mul_of_nonneg_right hm (by positivity)))
  exact Nat.le_of_lt_succ (by exact_mod_cast hc)

end Gram

end

end PositivePermanents
