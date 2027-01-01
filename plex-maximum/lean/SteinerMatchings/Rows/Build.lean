module

public import SteinerMatchings.Rows.Expansion

@[expose] public section

/-! Each selected list of rows has a single perpendicular degree. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices

namespace Rows

variable {d n r : ℕ} {v z : Vec (Fin n)}

open NearTransversals.OneBlock (repeatPoint Degree unit_repeat uniform_repeat)
open Exposure (slots readSlot)

variable {I : Type} [Fintype I] [DecidableEq I]

def masks (R : I → Row d n) (i : I) := (R i).mask

def degree (R : I → Row d n) := (slots (masks R)).card

def coeff (R : I → Row d n) (x : I → Word d n) := ∏ i, (R i).coeff (x i)

def build (m : ℕ) (R : I → Row d n) (v z : Vec (Fin n)) :=
  ∑ x, coeff R x * Sectors.word m v (slots (masks R)) (readSlot x) z

theorem word_poly {ι : Type} (m : ℕ) (v : Vec (Fin n)) (s : Finset ι) (f : ι → Fin n) :
    Contour.Poly (Sectors.word m v s f) := by
  unfold Sectors.word
  refine Contour.Poly.mul ?_ ((Sectors.herm_poly _).pow _)
  apply Contour.Poly.prod
  exact fun _ _ => (Contour.Poly.const _).mul (Sectors.across_poly _ _)

theorem build_poly (m : ℕ) (R : I → Row d n) (v : Vec (Fin n)) :
    Contour.Poly (build m R v) := by
  unfold build
  apply Contour.Poly.sum
  exact fun _ _ => (Contour.Poly.const _).mul (word_poly _ _ _ _)

theorem word_degree {ι : Type} (m : ℕ) (hv : energy v = 1) (s : Finset ι) (f : ι → Fin n) :
    Degree (repeatPoint v) s.card (Sectors.word m v s f) := by
  intro c z
  have hh := unit_repeat hv
  have he : herm v (OneBlock.spin (repeatPoint v) c z) = herm v z := by
    change overlap (repeatPoint v) (repeatPoint (OneBlock.spin (repeatPoint v) c z)) 0 = _
    rw [OneBlock.repeat_spin (uniform_repeat _),hh.turn_overlap]
    rfl
  rw [Sectors.word,Sectors.word,he,← mul_assoc,← prod_const,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  simp only [Sectors.cross,Sectors.across,OneBlock.repeat_spin (uniform_repeat _),
    hh.turn_perp,Pi.smul_apply,smul_eq_mul]
  ring

theorem build_degree (m : ℕ) (R : I → Row d n) (hv : energy v = 1) :
    Degree (repeatPoint v) (degree R) (build m R v) := by
  intro c z
  rw [build,build,mul_sum]
  exact sum_congr rfl fun x _ => by rw [word_degree m hv _ _ c z,mul_left_comm]; rfl

theorem product_slots (R : I → Row d n) (x : I → Word d n) (v z : Vec (Fin n)) :
    ∏ p ∈ slots (masks R), Sectors.cross v z (readSlot x p) =
      ∏ i, ∏ t ∈ (R i).mask, Sectors.cross v z (x i t) := by
  rw [slots, prod_filter, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  change (∏ y, if y ∈ (R i).mask then Sectors.cross v z (x i y) else 1) = _
  rw [← prod_filter,filter_mem_eq_inter,univ_inter]

theorem build_eq (m : ℕ) (R : I → Row d n) (v z : Vec (Fin n)) :
    build m R v z = (∏ i, (R i).term v z) * herm v z ^ (m - degree R) := by
  simp only [build,coeff,Sectors.word,product_slots,Row.term,Matrices.polynomial,Fintype.prod_sum,
    prod_mul_distrib,degree,sum_mul,mul_assoc]

end Rows

end

end SteinerMatchings
