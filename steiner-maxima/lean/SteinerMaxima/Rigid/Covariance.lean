module

public import SteinerMaxima.Rigid.Moments

@[expose] public section

/-! The two-slot test and the resulting variance inequality. -/

namespace SteinerMaxima.Rigid

open Finset SteinerMatchings PerfectCovers.Half PerfectCovers.Labelling SteinerMatchings.Signs
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {δ : ℝ} {E : System n} {q : Word d n → ℝ}
  {w : Column n} {μ : ℂ} {V : ℝ}

theorem cav_cs (hq : DistinctLaw q) (f g : Word d n → ℂ) :
    ‖cav q (fun x => f x * g x)‖^2 ≤
      av q (fun x => ‖f x‖^2) * av q (fun x => ‖g x‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_cav_le hq _) 2).trans ?_
  unfold av
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hq.nonneg x)
    (sq_nonneg _)) (fun x _ => mul_nonneg (hq.nonneg x) (sq_nonneg _)) ?_
  intro x _
  simp only [norm_mul]
  exact le_of_eq (by ring)

theorem unit_star {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj',hz]
  norm_num

theorem norm_mul_star {x y : ℂ} (hx : ‖x‖ = 1) : ‖conj x - y‖ = ‖x*y-1‖ := by
  conv_lhs => rw [← one_mul ‖_ - _‖,← hx,← norm_mul,mul_sub,unit_star hx,norm_sub_rev]

variable (h : Rigid.Scale d n δ) (hq : DistinctLaw q) (c : Centered w μ V 2)

include h hq c

theorem shift_eval (a : Fin d) :
    cav q (fun x => fluct w μ (x a)*conj (w (x a))) = (V:ℂ) := by
  have he (z) : fluct w μ z * conj (w z) =
      (V:ℂ) - μ*conj (fluct w μ z) := by
    rw [c.eq,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,← Complex.mul_conj',
      fluct,sub_mul,unit_star (c.unit z),map_sub]
    ring
  have hz : cav q (fun x => conj (fluct w μ (x a))) = 0 := by
    simpa only [cav,map_sum,map_mul,Complex.conj_ofReal,map_zero] using
      congrArg (starRingEnd ℂ) (shift_zero h hq c a)
  simp only [he,cav_sub,cav_const hq,cav_mul,hz,mul_zero,sub_zero]

theorem residue (a : Fin d) :
    ‖cav q (fun x => fluct w μ (x a) * conj (w (x a))^2)‖ ≤ 2*V := by
  let F (x : Word d n) := fluct w μ (x a) * (conj (w (x a))^2 - conj μ^2)
  have he : cav q F = cav q (fun x => fluct w μ (x a)*conj (w (x a))^2) := by
    simp only [F,mul_sub,mul_comm (fluct w μ _) (conj μ^2),cav_sub,cav_mul,
      shift_zero h hq c,mul_zero,sub_zero]
  rw [← he]
  refine (norm_cav_le hq _).trans ?_
  calc
    _ ≤ av q (fun x => 2 * ‖fluct w μ (x a)‖^2) := by
      apply av_mono hq
      intro x
      have hb : ‖conj (w (x a)) + conj μ‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_conj,Complex.norm_conj,c.unit]
        linarith only [c.norm]
      rw [show F x = fluct w μ (x a)*conj (fluct w μ (x a))*
          (conj (w (x a))+conj μ) by unfold F fluct; rw [map_sub]; ring,
        norm_mul,norm_mul,Complex.norm_conj,← sq,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by rw [av_mul,shift_sq h hq c]

theorem pair_eval (a b : Fin d) (hab : a ≠ b) :
    ‖∑ z, w z‖ * V ≤ ((n:ℝ)-1) *
      ‖cav q (fun x => fluct w μ (x a) * (conj (w (x a)) * conj (w (x b))))‖ + 2*V := by
  let B (x : Word d n) := fluct w μ (x a)*(conj (w (x a))*conj (w (x b)))
  let R (x : Word d n) := fluct w μ (x a)*conj (w (x a))^2
  have he : ((n:ℂ)-1) * cav q B = conj (∑ z, w z)*(V:ℂ) - cav q R := by
    have hh := cav_pair hq h.dn h.lo a b hab (fun z => fluct w μ z * conj (w z))
      (fun z => conj (w z))
    rw [show B = fun x => fluct w μ (x a)*conj (w (x a))*conj (w (x b))
      from funext fun _ => (mul_assoc _ _ _).symm] 
    rw [hh]
    have hid (z) : fluct w μ z * conj (w z) * ((∑ t, conj (w t)) - conj (w z)) =
        conj (∑ t, w t)*(fluct w μ z*conj (w z))- fluct w μ z*conj (w z)^2 := by
      rw [map_sum]; ring
    simp only [hid,cav_sub,cav_mul,shift_eval h hq c,R]
  have hv : ‖conj (∑ z, w z) * (V:ℂ)‖ = ‖∑ z, w z‖*V := by
    rw [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg c.nonneg]
  have hn : ‖(n:ℂ)-1‖ = (n:ℝ)-1 := by
    simpa using norm_nat_sub (show 1 ≤ n by have := h.size; omega)
  rw [← hv,sub_eq_iff_eq_add.mp (show conj (∑ z, w z)*(V:ℂ)-cav q R =
    ((n:ℂ)-1)*cav q B from he.symm)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,hn]
  exact add_le_add le_rfl (residue h hq c a)

theorem shift_error (a b : Fin d) (s : Finset (Fin d))
    (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b) (hs : insert a (insert b s) = univ) :
    ‖cav q (fun x => fluct w μ (x a) * (conj (w (x a)) * conj (w (x b)))) -
      cav q (fun x => fluct w μ (x a)*phaseProd w s x)‖^2 ≤
      V*av q (fun x => ‖phaseProd w univ x-1‖^2) := by
  let G (x : Word d n) := conj (w (x a))*conj (w (x b))-phaseProd w s x
  have he (x : Word d n) : ‖G x‖ = ‖phaseProd w univ x-1‖ := by
    have hu : ‖w (x a)*w (x b)‖ = 1 := by rw [norm_mul,c.unit,c.unit,one_mul]
    rw [show G x = conj (w (x a)*w (x b))-phaseProd w s x by simp only [map_mul,G],
      norm_mul_star hu,← hs,phaseProd,phaseProd,prod_insert (by simp [hab,ha]),prod_insert hb,mul_assoc]
  have hc := cav_cs hq (fun x => fluct w μ (x a)) G
  rw [shift_sq h hq c] at hc
  simp only [he] at hc
  simpa only [G,mul_sub,cav_sub] using hc

end

end SteinerMaxima.Rigid
