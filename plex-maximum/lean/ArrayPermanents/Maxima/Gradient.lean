module

public import ArrayPermanents.Maxima.Cap

@[expose] public section

/-! Single-slot optimality proves the stationary equations without derivatives. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

def grad (w : Weights d n) (u : Bundle d n) (i : Fin d) : Vec (Fin n) := fun t =>
  conj (∑ x ∈ univ.filter (fun x : Cell d n => x i = t),
    (√(n:ℝ):ℂ) * (prob w x:ℂ) * (∏ j ∈ univ.erase i, lift u (j,x j)))

theorem grad_slot (hn : 0 < n) (w : Weights d n) (u : Bundle d n) (i : Fin d)
    (a : Vec (Fin n)) :
    herm (grad w u i) a = slot w u i a := by
  rw [herm,slot_eq i.pos hn]
  conv_rhs => rw [← sum_fiberwise univ (fun x : Cell d n => x i)]
  refine sum_congr rfl fun t _ => ?_
  rw [grad,starRingEnd_self_apply,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]
  ring

theorem Winner.single (hu : Winner w ε u) (hd : 2 ≤ d) (i : Fin d)
    (a : Vec (Fin n)) (ha : energy a = 1) :
    ‖slot w u i a‖ ≤ ‖form w u‖ := by
  apply hu.best
  · intro j
    by_cases hj : j = i
    · simpa [hj] using ha
    · rw [Function.update_of_ne hj, hu.good.1 j]
  · obtain ⟨j,hj⟩ : ∃ j : Fin d, j ≠ i := by
      have hc : 0 < (univ.erase i).card := by simp; omega
      obtain ⟨j,hj⟩ := card_pos.mp hc
      exact ⟨j,(mem_erase.mp hj).1⟩
    refine ⟨j,?_⟩
    rw [corr,Function.update_of_ne hj,herm_self,hu.good.1 j]
    norm_num

theorem Winner.grad_limit (hu : Winner w ε u) (hd : 2 ≤ d) (hn : 0 < n) (i : Fin d) :
    energy (grad w u i) ≤ ‖form w u‖^2 := by
  let g := grad w u i
  by_cases hg : 0 < energy g
  · let c := √(energy g)
    have hc : 0 < c := sqrt_pos_of_pos hg
    have hc2 : c^2 = energy g := sq_sqrt hg.le
    have hi : ‖(c:ℂ)⁻¹‖ = c⁻¹ := by
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    have ht := hu.single hd i ((c:ℂ)⁻¹ • g)
      (by rw [energy_smul,hi,inv_pow,hc2,inv_mul_cancel₀ hg.ne'])
    rw [← grad_slot hn,herm_right,show grad w u i = g from rfl,herm_self,norm_mul,hi,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg,inv_mul_le_iff₀ hc,← hc2,sq] at ht
    exact hc2.symm.le.trans (pow_le_pow_left₀ hc.le (le_of_mul_le_mul_left ht hc) 2)
  · exact (not_lt.mp hg).trans (sq_nonneg _)

theorem Winner.gradient (hu : Winner w ε u) (hd : 2 ≤ d) (hn : 0 < n) (i : Fin d) :
    grad w u i = (‖form w u‖:ℂ) • u i := by
  let p := (‖form w u‖:ℂ) • u i
  let r := grad w u i - p
  have hp : energy p = ‖form w u‖^2 := by
    rw [show p = _ from rfl,energy_smul,hu.good.1 i,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_norm]
  have ho : herm p r = 0 := by
    have ha : herm (u i) (grad w u i) = (‖form w u‖:ℂ) := by
      rw [herm_swap,grad_slot hn,same]
      exact (congrArg conj hu.real).trans (Complex.conj_ofReal _)
    have hb : herm (u i) r = 0 := by
      unfold r p
      rw [herm_sub,ha,herm_right,herm_self,hu.good.1 i,Complex.ofReal_one,mul_one,sub_self]
    unfold p
    rw [herm_swap,herm_right,herm_swap r,hb,map_zero,mul_zero,map_zero]
  have he := energy_orth ho
  rw [hp,show p + r = grad w u i from add_sub_cancel _ _] at he
  have hr : energy r ≤ 0 := by linarith [hu.grad_limit hd hn i]
  apply sub_eq_zero.mp
  funext t
  have hq : ‖r t‖^2 ≤ energy r :=
    single_le_sum (f := fun j => ‖r j‖^2) (fun _ _ => sq_nonneg _) (mem_univ t)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hq.trans hr) (sq_nonneg _)))

theorem Winner.peak (hu : Winner w ε u) (hd : 2 ≤ d) (hn : 0 < n) : Peak w ε u where
  on := hu.good.1
  high := hu.good.2
  real := hu.real
  stationary i a := by
    rw [← grad_slot hn,hu.gradient hd hn,herm_swap,herm_right,map_mul,Complex.conj_ofReal,
      ← herm_swap]

end Bundles

end

end ArrayPermanents
