module

public import SteinerMatchings.Directions.Center

@[expose] public section

/-! The Gram comparison has leading constant one. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws

namespace Directions

variable {d n r : ℕ} {u v z : Vec (Fin n)} {ε b : ℝ}
open NearTransversals.Geometry (gram gram_mono gram_rank)

variable {w : Table (r+1) n}

def part (w : Table (r+1) n) (v : Vec (Fin n)) :=
  (value w v : ℂ) • view w v

def rem (w : Table (r+1) n) (v : Vec (Fin n)) := partner w v - part w v

theorem Peak.orth (hv : Peak w ε v) (h : Laws.Balanced w) (hn : 0 < n)
    (hr : 0 < r) (u : Vec (Fin n)) :
    herm (rem w v) (part w u) = 0 := by
  change herm (partner w v - part w v) ((value w u:ℂ) • view w u) = 0
  rw [herm_right,sub_first,pair_eval h,hv.stationary]
  have he : herm (part w v) (view w u) = (value w v:ℂ)*herm v u := by
    rw [part,herm_swap,herm_right,view_herm h hn hr,map_mul,Complex.conj_ofReal,← herm_swap]
  rw [he,sub_self,mul_zero]

theorem Peak.split (hv : Peak w ε v) (hu : Peak w ε u) (h : Laws.Balanced w)
    (hn : 0 < n) (hr : 0 < r) :
    herm (partner w v) (partner w u) =
      herm (part w v) (part w u) + herm (rem w v) (rem w u) := by
  have he := hv.orth h hn hr u
  have he' : herm (part w v) (rem w u) = 0 := by
    rw [herm_swap,hu.orth h hn hr,map_zero]
  have hh (x : Vec (Fin n)) : partner w x = rem w x + part w x := (sub_add_cancel _ _).symm
  have ha (a b c : Vec (Word (r+1) n)) : herm (a+b) c = herm a c + herm b c := by
    simp [herm,add_mul,sum_add_distrib]
  rw [hh v,hh u,herm_add,ha,ha,he,he',add_zero,zero_add,add_comm]

variable {ι : Type*} [Fintype ι] {U : ι → Vec (Fin n)}

theorem mass_lower (hp : ∀ i, Peak w ε (U i)) (h : Laws.Balanced w)
    (hn : 0 < n) (hr : 0 < r) (he : ε ≤ 1) :
    (1-ε)^4 * gram U ≤ gram (fun i => partner w (U i)) := by
  refine le_trans ?_ (gram_mono (fun i => part w (U i)) (fun i => rem w (U i)) _
    (fun i j => (hp i).split (hp j) h hn hr))
  rw [gram,gram,mul_sum]
  refine sum_le_sum ?_
  intro i _
  rw [mul_sum]
  refine sum_le_sum ?_
  intro j _
  have hx := sub_nonneg.mpr he
  rw [part,part,herm_scale,view_herm h hn hr,norm_mul,norm_mul,Complex.norm_conj,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,
    show (1-ε)^4 = ((1-ε)*(1-ε))^2 by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul ((hp i).high.trans (le_abs_self _)) ((hp j).high.trans (le_abs_self _))
      hx (abs_nonneg _)) 2) (sq_nonneg _)

theorem mass_upper (hp : ∀ i, Peak w ε (U i)) (h : Laws.Balanced w)
    (hn : 0 < n) (hr : 2 ≤ r)
    (hb : ∀ i j, i ≠ j → ‖herm (U i) (U j)‖ ≤ b) :
    gram (fun i => partner w (U i)) ≤ (Fintype.card ι:ℝ) + b^2 * gram U := by
  classical
  have he (i j) : ‖herm (partner w (U i)) (partner w (U j))‖^2 ≤
      (if i = j then 1 else 0) + b^2 * ‖herm (U i) (U j)‖^2 := by
    rw [partner_herm h hn,Complex.norm_conj,norm_pow]
    split_ifs with hij
    · subst j
      rw [herm_self,(hp i).unit,Complex.ofReal_one,norm_one,one_pow,one_pow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add,← mul_pow]
      have ht := unit_inner (hp i).unit (hp j).unit
      apply pow_le_pow_left₀ (by positivity)
      refine (pow_le_pow_of_le_one (norm_nonneg _) ht hr).trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hb i j hij) (norm_nonneg _)
  refine (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => he i j))).trans_eq ?_
  simp [sum_add_distrib,← mul_sum,gram]

end Directions

end

end SteinerMatchings
