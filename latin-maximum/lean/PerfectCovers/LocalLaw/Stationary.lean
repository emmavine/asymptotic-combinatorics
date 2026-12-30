module

public import PerfectCovers.LocalLaw.Factorization

@[expose] public section

/-! The contracted stationary equations, on a star and after summing over a part. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Local

variable {n : ℕ} {L : Square n} {U v : Point n} {C t : ℝ}
  {G : Type} [AddCommGroup G] [Fintype G] {a : Coord n → G} {χ : AddChar G ℂ}

theorem sum_graph (L : Square n) (f : Box n → ℂ) :
    ∑ y, (raw (graph L) y : ℂ)*f y =
      ∑ p : Cell n, f (put 0 p.1 p.2 (L p.1 p.2)) := by
  rw [box_sum 0]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (L x y)]
  · have he : raw (graph L) (put 0 x y (L x y)) = 1 := if_pos rfl
    rw [he,Complex.ofReal_one,one_mul]
  · intro z _ h
    have hz : raw (graph L) (put 0 x y z) = 0 := if_neg (Ne.symm h)
    rw [hz,Complex.ofReal_zero,zero_mul]
  · simp

theorem contract_cells (L : Square n) (U : Point n) (i : Fin 3) (x : Fin n) :
    contract (graph L) U i x =
      ∑ p ∈ cells L (i,x), row L U (i+1) p * row L U (i+2) p := by
  let f := fun y : Box n =>
    if y i = x then U (i+1,y (i+1))*U (i+2,y (i+2)) else 0
  have he := sum_graph L f
  rw [box_sum i] at he
  simp only [f,put_first,put_second,put_third,mul_ite,mul_zero] at he
  unfold contract wheel
  simp only [mul_assoc]
  rw [cells,sum_filter]
  refine Eq.trans ?_ (he.trans ?_)
  · symm
    rw [sum_eq_single x]
    · simp
    · intro a _ h
      simp [h]
    · simp
  · simp [vertex,row]

theorem reduced_pair (hv : flat v) (L : Square n) (U : Point n) (i : Fin 3) (p : Cell n) :
    productAt L v p * (1-row L (error U v) (i+1) p) * (1-row L (error U v) (i+2) p) =
      v (vertex L p i) * mean U v (i+1) * mean U v (i+2) *
      (row L U (i+1) p * row L U (i+2) p) := by
  rw [productAt,triple_prod i]
  simp only [row,error,sub_sub_cancel,vertex_first]
  calc
    _ = v (vertex L p i) * mean U v (i+1) * mean U v (i+2) *
        (U (vertex L p (i+1))*U (vertex L p (i+2))) *
        (v (vertex L p (i+1))*conj (v (vertex L p (i+1)))) *
        (v (vertex L p (i+2))*conj (v (vertex L p (i+2)))) := by ring
    _ = _ := by rw [mul_conj_eq (hv _),mul_conj_eq (hv _),mul_one,mul_one]

namespace Input

variable (h : Input L U v C t)
include h

theorem equation (i : Fin 3) (x : Fin n) :
    ∑ p ∈ cells L (i,x),
      productAt L v p * (1-row L (error U v) (i+1) p) * (1-row L (error U v) (i+2) p) =
      (n:ℂ)*main U v t*(1+ratio U v (i,x)) := by
  calc
    _ = ∑ p ∈ cells L (i,x), v (i,x) * mean U v (i+1) * mean U v (i+2) *
          (row L U (i+1) p * row L U (i+2) p) := by
      refine sum_congr rfl fun p hp => ?_
      have he : vertex L p i = (i,x) := mem_cells.mp hp
      rw [reduced_pair h.circle,he]
    _ = _ := by
      rw [← mul_sum, ← contract_cells,h.peak.coord,main,triple_prod i]
      have he : mean U v i * (1+ratio U v (i,x)) = conj (U (i,x))*v (i,x) :=
        proj_cancel h (i,x)
      calc
        _ = (n:ℂ)*t*(conj (U (i,x))*v (i,x))*mean U v (i+1)*mean U v (i+2) := by ring
        _ = _ := by rw [← he]; ring

theorem sum_pairs (i : Fin 3) :
    ∑ p, productAt L v p * (1-row L (error U v) (i+1) p) *
      (1-row L (error U v) (i+2) p) = (n:ℂ)^2*main U v t := by
  rw [← sum_part L i]
  simp only [h.equation,← mul_sum,sum_add_distrib,h.centered,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

end Input

end Local

end

end PerfectCovers
