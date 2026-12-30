module

public import ArrayPermanents.Angles.Basic

@[expose] public section

/-! Two isometric embeddings obtained from proper marginals. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real SteinerMatchings

namespace Bundles

variable {d n : ℕ} {w : Weights d n} {u v z : Bundle d n} {ε : ℝ}

def view (w : Weights d n) (i : Fin d) (a : Vec (Fin n)) (x : Cell d n) : ℂ :=
  (√(prob w x):ℂ) * ((√(n:ℝ):ℂ) * a (x i))

def partner (w : Weights d n) (i : Fin d) (u : Bundle d n) (x : Cell d n) : ℂ :=
  (√(prob w x):ℂ) * conj (∏ j ∈ univ.erase i, lift u (j,x j))

theorem square_prob (h : Polystochastic w) (x : Cell d n) :
    (√(prob w x):ℂ)^2 = (prob w x:ℂ) := by
  rw [← Complex.ofReal_pow,sq_sqrt (h.prob_nonneg x)]

theorem pair_eval (h : Polystochastic w) (hn : 0 < n) (u : Bundle d n) (i : Fin d)
    (a : Vec (Fin n)) :
    herm (partner w i u) (view w i a) = slot w u i a := by
  rw [herm,slot_eq i.pos hn]
  refine sum_congr rfl fun x _ => ?_
  simp only [partner,view,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  rw [← square_prob h x]
  ring

theorem avg (hn : 0 < n) (a b : Vec (Fin n)) :
    (∑ t, conj ((√(n:ℝ):ℂ) * a t) * ((√(n:ℝ):ℂ) * b t))/(n:ℂ) = herm a b := by
  have he (t : Fin n) : conj ((√(n:ℝ):ℂ) * a t) * ((√(n:ℝ):ℂ) * b t) =
      (n:ℂ) * (conj (a t) * b t) := by
    rw [map_mul,Complex.conj_ofReal,← Laws.root_sq n]
    ring
  simp only [he,← mul_sum,herm]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')

theorem view_herm (h : Polystochastic w) (hn : 0 < n) (hd : 2 ≤ d) (i : Fin d)
    (a b : Vec (Fin n)) :
    herm (view w i a) (view w i b) = herm a b := by
  rw [herm,← avg hn,← h.one_complex hd hn i (fun t =>
    conj ((√(n:ℝ):ℂ) * a t) * ((√(n:ℝ):ℂ) * b t))]
  refine sum_congr rfl fun x _ => ?_
  simp only [view,map_mul,Complex.conj_ofReal,← square_prob h x]
  ring

theorem proper_erase (i : Fin d) : univ.erase i ≠ (univ : Finset (Fin d)) :=
  fun he => notMem_erase i _ (he.symm ▸ mem_univ i)

theorem partner_herm (h : Polystochastic w) (hn : 0 < n) (i : Fin d)
    (u v : Bundle d n) :
    herm (partner w i u) (partner w i v) = conj (∏ j ∈ univ.erase i, herm (u j) (v j)) := by
  let f := fun j t => conj (lift u (j,t)) * lift v (j,t)
  have he (j : Fin d) : (∑ t, f j t)/(n:ℂ) = herm (u j) (v j) := avg hn _ _
  rw [herm]
  simp_rw [← he]
  rw [← h.prod_complex hn (proper_erase i) f,map_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [partner,f,prod_mul_distrib,← map_prod,map_mul,Complex.conj_ofReal,
    starRingEnd_self_apply]
  rw [← square_prob h x]
  ring

theorem view_unit (h : Polystochastic w) (hn : 0 < n) (hd : 2 ≤ d) (i : Fin d)
    {a : Vec (Fin n)} (ha : energy a = 1) :
    energy (view w i a) = 1 := by
  apply Complex.ofReal_injective
  rw [← herm_self,view_herm h hn hd,herm_self,ha]

theorem partner_unit (h : Polystochastic w) (hn : 0 < n) (i : Fin d) (hu : unit u) :
    energy (partner w i u) = 1 := by
  apply Complex.ofReal_injective
  rw [← herm_self,partner_herm h hn]
  simp [herm_self,hu _]

end Bundles

end

end ArrayPermanents
