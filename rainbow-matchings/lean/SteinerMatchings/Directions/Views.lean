module

public import SteinerMatchings.Laws.Product
public import NearTransversals.CapMaximum

@[expose] public section

/-! Two isometric embeddings of unit directions into block space. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws

namespace Directions

variable {d n r : ℕ} {u v z : Vec (Fin n)} {ε b : ℝ}

def atPlace (w : Table d n) (i : Fin d) (u v : Vec (Fin n)) :=
  evaluate w (Function.update (fun _ => v) i u)

def value (w : Table d n) (v : Vec (Fin n)) : ℝ := (Laws.form w v).re

structure Peak (w : Table d n) (ε : ℝ) (v : Vec (Fin n)) : Prop where
  unit : energy v = 1
  high : 1-ε ≤ value w v
  real : Laws.form w v = (value w v : ℂ)
  stationary : ∀ i u, atPlace w i u v = (value w v : ℂ) * herm v u

def view (w : Table (r+1) n) (u : Vec (Fin n)) (x : Word (r+1) n) : ℂ :=
  ((√(w x) / √(n:ℝ)^r : ℝ) : ℂ) * u (x 0)

def partner (w : Table (r+1) n) (v : Vec (Fin n)) (x : Word (r+1) n) : ℂ :=
  ((√(w x) / √(n:ℝ) : ℝ) : ℂ) * conj (∏ j : Fin r, v (x j.succ))

variable {w : Table (r+1) n}

theorem cons_eval (w : Table (r+1) n) (u v : Vec (Fin n)) :
    atPlace w 0 u v =
      ∑ x, coefficient w x * (u (x 0) * ∏ j : Fin r, v (x j.succ)) := by
  simp only [atPlace,evaluate,Fin.prod_univ_succ,Function.update_self,
    Function.update_of_ne (Fin.succ_ne_zero _)]

theorem pair_eval (h : Laws.Balanced w) (u v : Vec (Fin n)) :
    herm (partner w v) (view w u) = atPlace w 0 u v := by
  rw [herm,cons_eval]
  refine sum_congr rfl ?_
  intro x _
  have hx : (√(w x):ℂ)^2 = w x := by rw [← Complex.ofReal_pow,sq_sqrt (h.nonneg x)]
  simp only [partner,view,coefficient,map_mul,map_div₀,map_pow,Complex.ofReal_mul,Complex.conj_ofReal,starRingEnd_self_apply,
    Complex.ofReal_div,Complex.ofReal_pow,pow_succ]
  rw [← hx]
  ring

theorem view_herm (h : Laws.Balanced w) (hn : 0 < n) (hr : 0 < r)
    (u v : Vec (Fin n)) :
    herm (view w u) (view w v) = herm u v := by
  rw [herm,Laws.sum_cons,herm]
  refine sum_congr rfl ?_
  intro i _
  have hx (y : Word r n) :
      conj (view w u (Laws.cons i y)) * view w v (Laws.cons i y) =
        (w (Laws.cons i y) : ℂ) * (conj (u i)*v i) / (n:ℂ)^r := by
    simp only [view,cons_zero,map_mul,map_div₀,map_pow,Complex.ofReal_mul,Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_pow]
    have he : (√(w (Laws.cons i y)):ℂ)^2 = w (Laws.cons i y) := by
      rw [← Complex.ofReal_pow,sq_sqrt (h.nonneg _)]
    rw [← he,← root_sq n,← pow_mul,Nat.mul_comm 2 r,pow_mul]
    ring
  simp only [hx,← sum_div,← sum_mul,← Complex.ofReal_sum,h.tail_sum hr,Complex.ofReal_pow,
    Complex.ofReal_natCast]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem partner_herm (h : Laws.Balanced w) (hn : 0 < n) (u v : Vec (Fin n)) :
    herm (partner w u) (partner w v) = conj ((herm u v)^r) := by
  rw [← copies_herm,herm,Laws.sum_cons,sum_comm,herm,map_sum]
  refine sum_congr rfl ?_
  intro y _
  have hx (i : Fin n) :
      conj (partner w u (Laws.cons i y)) * partner w v (Laws.cons i y) =
        (w (Laws.cons i y) : ℂ) * conj (conj (copies r u y) * copies r v y) / (n:ℂ) := by
    simp only [partner,cons_succ,map_mul,map_div₀,map_pow,Complex.ofReal_mul,Complex.conj_ofReal,Complex.ofReal_div,
      starRingEnd_self_apply,copies,Laws.lift]
    have he : (√(w (Laws.cons i y)):ℂ)^2 = w (Laws.cons i y) := by
      rw [← Complex.ofReal_pow,sq_sqrt (h.nonneg _)]
    rw [← he,← root_sq n]
    ring
  simp only [hx,← sum_div,← sum_mul,← Complex.ofReal_sum,h.head hn,Complex.ofReal_natCast]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem view_unit (h : Laws.Balanced w) (hn : 0 < n) (hr : 0 < r)
    (hu : energy u = 1) : energy (view w u) = 1 := by
  apply Complex.ofReal_injective
  rw [← herm_self,view_herm h hn hr,herm_self,hu]

theorem partner_unit (h : Laws.Balanced w) (hn : 0 < n) (hu : energy u = 1) :
    energy (partner w u) = 1 := by
  apply Complex.ofReal_injective
  rw [← herm_self,partner_herm h hn,herm_self,hu]
  simp

end Directions

end

end SteinerMatchings
