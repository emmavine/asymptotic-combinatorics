module

public import SteinerMaxima.Kernels.Centered
public import SteinerMaxima.Kernels.Raw

@[expose] public section

/-! Local estimates sufficient for the row and collision costs. -/

namespace SteinerMaxima.Kernels

open Finset SteinerMatchings NearTransversals NearTransversals.Contour NearTransversals.Prox
open Shift Tensor SteinerMatchings.Directions
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n d : ℕ} {u : Phase n} {v : Vec (Fin n)} {a ε : ℝ} {E : System n}
  {t : Shift.Table n} {B : Vec2 n} {C : Vec3 n} {D : Vec4 n}

structure Envelope (t : Shift.Table n) : Prop where
  two : ∀ x y, ‖Tensor.two t x y‖ ≤ 1001/(n:ℝ)
  three : ∀ x y, ∑ z, ‖Tensor.three t x y z‖ ≤ 1001/(n:ℝ)
  four : ∀ x y z, ∑ w, ‖Tensor.four t x y z w‖ ≤ 1001/(n:ℝ)^2
  repeated3 : ∀ x y, ‖Tensor.three t x y y‖ ≤ 1001/(n:ℝ)^2
  repeated4 : ∀ x y z, ‖Tensor.four t x y z z‖ ≤ 1001/(n:ℝ)^3

theorem repeated_last3 (E : System n) (x y : Fin n) : w3 E x y y = 1 := by
  rw [swap3,last3,repeat3]

theorem repeated_last4 (E : System n) (x y z : Fin n) : w4 E x y z z = 1 := by
  rw [middle4,swap4,last4,middle4 E z x z,repeat4]

theorem line_bound {f : Fin n → ℂ} {g : Fin n → ℝ} (hn : 0 < n) (j : ℕ)
    (hc : ∀ i, ‖f i‖ ≤ (g i + 1000)/(n:ℝ)^(j+1)) (hg : ∑ i, g i = n) :
    ∑ i, ‖f i‖ ≤ 1001/(n:ℝ)^j := by
  apply (sum_le_sum (s := univ) (fun i _ => hc i)).trans_eq
  rw [← sum_div,sum_add_distrib,hg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem flat_bound {f : Fin n → ℂ} (hn : 0 < n) (j : ℕ)
    (hc : ∀ i, ‖f i‖ ≤ 1001/(n:ℝ)^(j+1)) :
    ∑ i, ‖f i‖ ≤ 1001/(n:ℝ)^j := by
  apply (sum_le_sum (s := univ) (fun i _ => hc i)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem Envelope.double_four (ht : Envelope t) (hn : 0 < n) (x y : Fin n) :
    ∑ z, ∑ w, ‖Tensor.four t x y z w‖ ≤ 1001/(n:ℝ) := by
  apply (sum_le_sum (s := univ) (fun z _ => ht.four x y z)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem Envelope.four_bound (ht : Envelope t) : Pinned.FourBound t := by
  intro x y z
  exact (ht.four x y z).trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem Envelope.piled (ht : Envelope t) : FreeRows.Piled t := by
  constructor
  · intro x
    exact (ht.repeated3 x x).trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  · intro x y
    exact (ht.repeated4 x x y).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem Envelope.pair (ht : Envelope t) (hn : 0 < n) (x y : Fin n) :
    ∑ j, ‖t x y j‖ ≤ 100000/(n:ℝ) := by
  rw [Pinned.pair_expand]
  apply (add_le_add (ht.two x y) (add_le_add (ht.three x y) (ht.double_four hn x y))).trans
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

end

end SteinerMaxima.Kernels
