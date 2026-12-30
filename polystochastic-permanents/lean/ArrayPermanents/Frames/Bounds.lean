module

public import ArrayPermanents.Frames.Slices

@[expose] public section

/-! Uniform pointwise bound by the reciprocal stationary value. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

theorem slice_bound (h : Polystochastic w) (hn : 0 < n) (hd : 3 ≤ d) (hu : unit u)
    (i : Fin d) (t : Fin n) :
    (∑ x ∈ univ.filter (fun x : Cell d n => x i = t),
      (n:ℝ)*prob w x * ∏ j ∈ univ.erase i, ‖lift u (j,x j)‖) ≤ 1 := by
  obtain ⟨j,hj⟩ : ∃ j : Fin d, j ≠ i := by
    have hc : 0 < (univ.erase i).card := by simp; omega
    obtain ⟨j,hj⟩ := card_pos.mp hc
    exact ⟨j,(mem_erase.mp hj).1⟩
  let S := (univ.erase i).erase j
  have hm := mem_erase.mpr ⟨hj,mem_univ j⟩
  have hp : insert i ({j} : Finset (Fin d)) ≠ univ := by
    intro he
    have hc := congrArg card he
    rw [card_insert_of_notMem (by simp [hj.symm]),card_singleton,card_univ,
      Fintype.card_fin] at hc
    omega
  have hq : insert i S ≠ univ := by
    intro he
    have hh : j ∈ insert i S := he.symm ▸ mem_univ j
    simp [hj,S] at hh
  have h₁ := slice_square h hn hu i t {j} (by simp [hj.symm]) hp
  have h₂ := slice_square h hn hu i t S (by simp [S]) hq
  simp only [prod_singleton] at h₁
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  conv_rhs => rw [mul_one,show (2:ℝ) = 1+1 from by norm_num]
  conv_rhs => lhs; rw [← h₁]
  conv_rhs => rhs; rw [← h₂]
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_prod_erase _ _ hm]
  have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (h.prob_nonneg x)
  let a := ‖lift u (j,x j)‖
  let b := ∏ k ∈ S, ‖lift u (k,x k)‖
  change _ * (_ * (a*b)) ≤ _ * a^2 + _ * b^2
  linarith only [mul_nonneg hx (sq_nonneg (a-b))]

theorem Winner.sup (hu : Winner w ε u) (h : Polystochastic w) (hn : 0 < n)
    (hd : 3 ≤ d) (he : small ε) (p : ArrayPermanents.Coord d n) :
    ‖lift u p‖ ≤ 1 / ‖form w u‖ := by
  obtain ⟨i,t⟩ := p
  have hp := (hu.peak (by omega) hn).lower he
  rw [le_div_iff₀ (by linarith),mul_comm]
  have hb := slice_bound h hn hd hu.good.1 i t
  have hc := hu.coord (by omega) hn i t
  have ht := norm_sum_le (univ.filter (fun x : Cell d n => x i = t)) (fun x => ((n:ℂ)*(prob w x:ℂ)) *
    (∏ j ∈ univ.erase i, lift u (j,x j)))
  rw [hc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_norm,Complex.norm_conj] at ht
  simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (h.prob_nonneg _),norm_prod] at ht
  exact ht.trans hb

end Bundles

end

end ArrayPermanents
