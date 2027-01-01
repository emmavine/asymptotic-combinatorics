module

public import SteinerMatchings.Matrices.Entries

@[expose] public section

/-! Separating the two kinds of pairs and removing the redundant axial term. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions

namespace Matrices

variable {r n : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)} {t : ℝ}

def diag (w : Table (r+2) n) (v : Vec (Fin n)) (x : Word (r+2) n) :=
  if x 0 = x (Fin.succ 0) then entry w v x else 0

def off (w : Table (r+2) n) (v : Vec (Fin n)) (x : Word (r+2) n) :=
  if x 0 = x (Fin.succ 0) then 0 else entry w v x

theorem diag_off (w : Table (r+2) n) (v : Vec (Fin n)) (x : Word (r+2) n) :
    diag w v x + off w v x = entry w v x := by
  unfold diag off
  split <;> simp

theorem diag_le (w : Table (r+2) n) (v : Vec (Fin n)) (x : Word (r+2) n) :
    ‖diag w v x‖ ≤ ‖entry w v x‖ := by
  unfold diag
  split <;> simp

theorem off_le (w : Table (r+2) n) (v : Vec (Fin n)) (x : Word (r+2) n) :
    ‖off w v x‖ ≤ ‖entry w v x‖ := by
  unfold off
  split <;> simp

theorem off_no_ties {x : Word (r+2) n} (hx : ‖off w v x‖ ≠ 0) :
    Exposure.ties (front r) x = 0 := by
  have hn : x 0 ≠ x (Fin.succ 0) := by
    intro he
    exact hx (by rw [off,if_pos he,norm_zero])
  rw [Exposure.ties_zero,← card_image_iff,front_card]
  rw [front,image_insert,image_singleton,card_pair hn]

theorem center_diag (hw : Balanced w) (hn : 0 < n) (hr : 2 ≤ r) (x : Word (r+2) n) :
    diag w (Laws.center n) x = 0 := by
  simp [diag,entry,center_reduced hw hn hr]

theorem across_orth (hv : energy v = 1) (z : Vec (Fin n)) : herm v (Sectors.across v z) = 0 := by
  have he : Sectors.across v z = z - herm v z • v := by
    funext i
    rw [Sectors.across_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm (herm v z)]
  rw [he,herm_sub,herm_right,herm_self,hv,Complex.ofReal_one,mul_one,sub_self]

theorem reduced_apply (hv : energy v = 1) (z : Vec (Fin n)) :
    evaluate w (Fin.cons (Sectors.across v z) (Fin.cons (Sectors.across v z) (fun _ => v))) =
      ∑ i, ∑ j, reduced w v i j * Sectors.across v z i * Sectors.across v z j := by
  let y := Sectors.across v z
  have hh : ∑ i, ∑ j, (value w v:ℂ) * axis v (i,j) * y i * y j =
      (value w v:ℂ) * herm v y ^ 2 := by
    rw [herm,sq,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [axis]
    ring
  rw [show herm v y = 0 from across_orth hv z,zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  rw [raw_apply]
  simp only [reduced,sub_mul,sum_sub_distrib]
  exact (sub_eq_self.mpr hh).symm

end Matrices

end

end SteinerMatchings
