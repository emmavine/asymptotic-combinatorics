module

public import PerfectCovers.LocalLaw.Stationary

@[expose] public section

/-! Only quadratic and cubic errors remain after summing the three contractions. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

theorem full_cubic (h : Input L U v C t) :
    ∑ p, productAt L U p = (n:ℂ)^2 * t := by
  have he := h.peak.cubic_eq
  simp only [cubic,probability, Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_natCast,div_mul_eq_mul_div,← sum_div] at he
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast h.peak.size.ne'
  rw [div_eq_iff (pow_ne_zero _ hp),sum_graph] at he
  exact he.trans (mul_comm ..)

theorem term_cubic (hv : flat v) (L : Square n) (U : Point n) (p : Cell n) :
    productAt L v p * ∏ i, (1-row L (error U v) i p) =
      (∏ i, mean U v i)*productAt L U p := by
  rw [productAt,productAt,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [row,error,sub_sub_cancel,vertex_first]
  calc
    _ = (mean U v i * U (vertex L p i)) *
        (v (vertex L p i) * conj (v (vertex L p i))) := by ring
    _ = _ := by rw [mul_conj_eq (hv _),mul_one]

def pair (L : Square n) (v e : Point n) (i j : Fin 3) : ℂ :=
  ∑ p, productAt L v p * (row L e i p * row L e j p)

def triple (L : Square n) (v e : Point n) : ℂ :=
  ∑ p, productAt L v p * (row L e 0 p * row L e 1 p * row L e 2 p)

theorem sum_cubic (h : Input L U v C t) :
    ∑ p, productAt L v p * ∏ i, (1-row L (error U v) i p) = (n:ℂ)^2 * main U v t := by
  simp only [term_cubic h.circle,← mul_sum,full_cubic h,main]
  ring

theorem cancellation (h : Input L U v C t) :
    ∑ p, productAt L v p - (n:ℂ)^2 * main U v t =
      pair L v (error U v) 0 1 + pair L v (error U v) 1 2 +
      pair L v (error U v) 2 0 - 2*triple L v (error U v) := by
  let e := error U v
  let X := fun i : Fin 3 => ∑ p, productAt L v p *
    (1-row L e (i+1) p) * (1-row L e (i+2) p)
  let Y := ∑ p, productAt L v p * ∏ i, (1-row L e i p)
  have he : (n:ℂ)^2 * main U v t = X 0 + X 1 + X 2 - 2*Y := by
    have hx (i) : X i = _ := h.sum_pairs i
    have hy : Y = _ := sum_cubic h
    rw [hx,hx,hx,hy]
    ring
  rw [he]
  simp only [X,Y,pair,triple,e,Fin.prod_univ_three,mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  norm_num [show (2:Fin 3)+1 = 0 by decide,show (2:Fin 3)+2 = 1 by decide,
    show (1:Fin 3)+2 = 0 by decide,show (1:Fin 3)+1 = 2 by decide]
  ring

theorem diff_cancel (h : Input L U v C t) :
    ∑ p, diff L v p - (n:ℂ)^2 * (main U v t-1) =
      pair L v (error U v) 0 1 + pair L v (error U v) 1 2 +
      pair L v (error U v) 2 0 - 2*triple L v (error U v) := by
  rw [← cancellation h]
  simp [diff,sum_sub_distrib,Cell]
  ring

end Local

end

end PerfectCovers
