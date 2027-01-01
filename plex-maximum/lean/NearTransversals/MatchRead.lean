module

public import NearTransversals.MatchOrders
public import NearTransversals.SinglePair
public import NearTransversals.ProjectedRead

@[expose] public section

/-! Reading a word of ordered triples in the common alphabet. -/

namespace NearTransversals.OneBlock

open Finset Function
open scoped Classical

noncomputable section

variable {n k : ℕ} {E : System n}

open Moments Prox

def matchWord (v : Fin k → Box n) (z : Plane n) :=
  (∏ p, letter z (matchLetter v p)) * axial (fun _ => 1) z^(n-3*k)

theorem match_read (hk : 3*k ≤ n) (v : Fin k → Box n) :
    pair (matchWord v) blockTest =
      if Injective (matchLetter v) then weight n (3*k) else 0 := by
  have hc : (univ : Finset (Fin k × Fin 3)).card = 3*k := by simp [Nat.mul_comm]
  have he := read_retained (fun _ => (1:ℂ)) univ (matchLetter v) (hc.trans_le hk)
  change reading (matchWord v) = _
  unfold matchWord
  simpa only [hc,coe_univ,Set.injOn_univ,map_one,prod_const_one,mul_one] using he

theorem match_eq (hn : 0 < n) (v : Fin k → Box n) (z : Plane n) :
    matchWord v z =
      (∏ t, boxProd (scaled (repeatPoint z)) (v t)) * linear z ^ (n-3*k) := by
  have he : axial (fun _ => 1) z = linear z := by
    have ht := axial_scaled hn (center n) (repeatPoint z) 0
    rw [scaled_center hn] at ht
    exact ht
  rw [matchWord,Fintype.prod_prod_type,he]
  rfl

theorem matchWord_poly (v : Fin k → Box n) : Contour.Poly (matchWord v) := by
  unfold matchWord
  apply Contour.Poly.mul _ ((axial_poly _).pow _)
  apply Contour.Poly.prod
  exact fun _ _ => (Contour.Poly.const _).mul (Contour.Poly.coord _)

theorem partial_match (hn : 0 < n) (w : Array3 n) (k : ℕ) :
    partialPower w k = fun z =>
      ∑ v : Fin k → Box n, ((∏ t, probability w (v t) : ℝ) : ℂ) * matchWord v z := by
  funext z
  rw [partialPower,cubicForm,form_scaled hn,cubic,Fintype.sum_pow,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [match_eq hn,prod_mul_distrib,Complex.ofReal_prod,mul_assoc]

end

end NearTransversals.OneBlock
