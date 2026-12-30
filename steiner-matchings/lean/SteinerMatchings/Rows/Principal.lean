module

public import SteinerMatchings.Rows.Series
public import SteinerMatchings.Reading.Conclusion

@[expose] public section

/-! The constant sector at order zero and the diagonal contribution at the boundary. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices

namespace Rows

variable {d n r : ℕ} {v z : Vec (Fin n)}

variable {w : Table (r+2) n} {j k : ℕ}

def axial (r j : ℕ) : Choice r j := fun _ => none

theorem axial_degree (w : Table (r+2) n) (v : Vec (Fin n)) (p j : ℕ) :
    degree (bundle w v p (axial r j)) = 2*j+p := by
  rw [bundle_degree]
  simp [axial,mul_comm]

theorem center_zero (D : Finset (Fin n)) (k l : ℕ)
    (h : Matrices.Data w (Laws.center n)) :
    orderTerm w D k 0 l (Laws.center n) 0 = 1 := by
  rw [orderTerm,sum_eq_single (axial r 0)]
  · have hh : value w (Laws.center n) = 1 := by
      rw [value,center_eval h.bal h.order (by omega),Complex.one_re]
    have he (z : Vec (Fin n)) : build (n-D.card)
        (bundle w (Laws.center n) 0 (axial r 0)) (Laws.center n) z =
        herm (Laws.center n) z ^ (n-D.card) := by
      rw [build_eq,axial_degree]
      simp only [Index,Fintype.prod_sum_type]
      simp
    have hu (x : Fin n) : Directions.scaled (Laws.center n) x = 1 := by
      rw [Directions.scaled,Laws.center,one_div,mul_inv_cancel₀ (Laws.root_ne h.order)]
    simp only [item,prefactor,hh,axial_degree,show 2*0+0 = 0 by decide,Nat.zero_le,
      if_true,funext he,Reading.axis_value _ h.order,hu]
    simp
  · intro u _ hn
    exact (hn (funext fun i => Fin.elim0 i)).elim
  · exact fun hn => (hn (mem_univ _)).elim

theorem diagonal_term (h : Matrices.Data w v) (hz : Laws.linear v = 0)
    (z : Vec (Fin n)) :
    (row w v none).term v z =
      ((((r+2).choose 2:ℕ):ℂ) * (value w v:ℂ)/n) * Diagonal.pair v z := by
  change Matrices.polynomial (pooled w v) (front r) v z = _
  have he : Matrices.polynomial (pooled w v) (front r) v z =
      (((r+2).choose 2:ℕ):ℂ) * Matrices.polynomial (diag w v) (front r) v z := by
    rw [Matrices.polynomial,Matrices.polynomial,mul_sum]
    exact sum_congr rfl fun x _ => mul_assoc _ _ _
  rw [he,diag_eval h.order h.rep (by have := h.dim; omega) hz]
  ring

theorem axial_build (h : Matrices.Data w v) (hz : Laws.linear v = 0)
    (j : ℕ) (z : Vec (Fin n)) :
    build n (bundle w v 2 (axial r j)) v z =
      ((((r+2).choose 2:ℕ):ℂ) * (value w v:ℂ)/n)^j *
      (Diagonal.pair v z ^ j * Laws.linear z ^ 2 * herm v z ^ (n-(2*j+2))) := by
  rw [build_eq,axial_degree,Fintype.prod_sum_type]
  simp only [bundle,Sum.elim_inl,Sum.elim_inr,axial,diagonal_term h hz,free_eval _ h.order hz,
    prod_const,card_univ,Fintype.card_fin,mul_pow]
  ring

def lead (w : Table d n) (v : Vec (Fin n)) (k j : ℕ) : ℝ :=
  (k.choose j:ℕ) * (value w v)^k * ((d.choose 2:ℕ)/(n:ℝ))^j

theorem axial_item (h : Matrices.Data w v) (hz : Laws.linear v = 0)
    (hj : j ≤ k) {l : ℕ} (hl : 2*j+2 ≤ l) :
    item w ∅ k 2 l v (axial r j) = (lead w v k j:ℂ) * Diagonal.moment j v := by
  simp only [item,axial_degree,if_pos hl,card_empty,Nat.sub_zero,funext (axial_build h hz j),
    Sectors.bracket_scale,Diagonal.moment]
  rw [← mul_assoc]
  congr 1
  simp only [prefactor,lead,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_div]
  have he : (value w v:ℂ)^(k-j) * (value w v:ℂ)^j = (value w v:ℂ)^k := by
    rw [← pow_add,Nat.sub_add_cancel hj]
  simp only [div_pow,mul_pow]
  rw [← he]
  ring

end Rows

end

end SteinerMatchings
