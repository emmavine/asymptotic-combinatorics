module

public import SteinerMatchings.Rows.Bundle

@[expose] public section

/-! The power of the completed block form with free letters. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices

namespace Rows

variable {d n r : ℕ} {v z : Vec (Fin n)}

variable {j p k h m : ℕ} {w : Table (r+2) n}

theorem unused (hj : j ≤ k) (hm : (r+2)*k+h=m) (hp : p ≤ h)
    (w : Table (r+2) n) (v : Vec (Fin n)) (u : Choice r j) :
    m - degree (bundle w v p u) =
      (∑ i, ((r+2)-(row w v (u i)).mask.card)) + (r+2)*(k-j) + (h-p) := by
  have he : (∑ i, ((r+2)-(row w v (u i)).mask.card)) +
      (∑ i, (row w v (u i)).mask.card) = (r+2)*j := by
    rw [← sum_add_distrib]
    have hc (i : Fin j) : (r+2)-(row w v (u i)).mask.card + (row w v (u i)).mask.card =
        r+2 := Nat.sub_add_cancel ((card_le_univ _).trans_eq (Fintype.card_fin _))
    simp [hc,mul_comm]
  rw [bundle_degree,Nat.mul_sub]
  have hu := Nat.mul_le_mul_left (r+2) hj
  omega

theorem bundle_product (hf : FreeMode v h p) (hn : 0 < n) (hj : j ≤ k)
    (hm : (r+2)*k+h=m) (w : Table (r+2) n) (u : Choice r j) (z : Vec (Fin n)) :
    build m (bundle w v p u) v z = (∏ i, part w v z (u i)) *
      (herm v z ^ (r+2))^(k-j) * Laws.linear z ^ h := by
  rw [build_eq,unused hj hm hf.le,Fintype.prod_sum_type,pow_add,pow_add,
    pow_mul _ (r+2),← hf.eval hn r z]
  simp only [bundle,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,
    part,prod_mul_distrib,prod_pow_eq_pow_sum]
  ring

def profile (w : Table (r+2) n) (v : Vec (Fin n)) (p m j : ℕ) (z : Vec (Fin n)) :=
  ∑ u : Choice r j, build m (bundle w v p u) v z

theorem profile_poly (w : Table (r+2) n) (v : Vec (Fin n)) (p m j : ℕ) :
    Contour.Poly (profile w v p m j) := by
  unfold profile
  apply Contour.Poly.sum
  exact fun _ _ => build_poly _ _ _

theorem profile_eval (hf : FreeMode v h p) (hn : 0 < n) (hj : j ≤ k)
    (hm : (r+2)*k+h=m) (w : Table (r+2) n) (z : Vec (Fin n)) :
    profile w v p m j z = (∑ l, part w v z l)^j *
      (herm v z ^ (r+2))^(k-j) * Laws.linear z ^ h := by
  rw [profile,Fintype.sum_pow,sum_mul,sum_mul]
  exact sum_congr rfl fun u _ => bundle_product hf hn hj hm w u z

def prefactor (w : Table (r+2) n) (v : Vec (Fin n)) (k j : ℕ) :=
  ((k.choose j:ℕ):ℂ) * (value w v:ℂ)^(k-j)

theorem power_expansion (hd : Matrices.Data w v) (hf : FreeMode v h p) (hm : (r+2)*k+h=m) :
    Laws.power w k h = fun z =>
      ∑ j ∈ range (k+1), prefactor w v k j * profile w v p m j z := by
  funext z
  rw [Laws.power,expansion hd,add_comm,add_pow,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [profile_eval hf hd.order (Nat.le_of_lt_succ (mem_range.mp hj)) hm,prefactor,mul_pow]
  ring

end Rows

end

end SteinerMatchings
