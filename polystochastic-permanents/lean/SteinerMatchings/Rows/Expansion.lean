module

public import SteinerMatchings.Rows.Kinds

@[expose] public section

/-! Pooling all diagonal terms and expanding the symmetric form in a direction. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices

namespace Rows

variable {d n r : ℕ} {v z : Vec (Fin n)}

variable {w : Table (r+2) n}

def part (w : Table (r+2) n) (v z : Vec (Fin n)) (k : Kind r) :=
  (row w v k).term v z * herm v z ^ ((r+2)-(row w v k).mask.card)

def residue (w : Table (r+2) n) (v z : Vec (Fin n)) :=
  Matrices.polynomial (diag w v) (front r) v z * herm v z ^ r

theorem layer_mask (h : Matrices.Data w v) (z : Vec (Fin n)) (s : Mask r) :
    layer w v z s.val = (if s.val.card = 2 then residue w v z else 0) +
      part w v z (some s) := by
  rw [part,row_some]
  by_cases hs : s.val.card = 2
  · have he := same_size h.sym v z (s := s.val) (t := front r) (hs.trans (front_card _).symm)
    rw [layer,he,mixed,front_slot,← pair_split h.order h.unit,if_pos hs,hs,
      Nat.add_sub_cancel,residue,add_mul,row,if_pos hs]
    rfl
  · rw [if_neg hs,zero_add,row,if_neg hs,Row.term]
    exact congrArg (· * herm v z ^ ((r+2)-s.val.card)) (wide_eval h.order w v z s.val).symm

theorem mask_sum (f : Finset (Fin (r+2)) → ℂ) :
    ∑ s : Mask r, f s.val = ∑ s : Finset (Fin (r+2)), if 2 ≤ s.card then f s else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (fun s => by simp) f).symm

theorem pair_count (c : ℂ) :
    ∑ s : Mask r, (if s.val.card = 2 then c else 0) = (((r+2).choose 2:ℕ):ℂ) * c := by
  rw [mask_sum (r := r) (fun s => if s.card = 2 then c else 0)]
  have he (s : Finset (Fin (r+2))) :
      (if 2 ≤ s.card then if s.card = 2 then c else 0 else 0) = if s.card = 2 then c else 0 := by
    split_ifs <;> first | rfl | omega
  simp only [he]
  have hu : (univ : Finset (Finset (Fin (r+2)))).filter (fun s => s.card = 2) =
      (univ : Finset (Fin (r+2))).powersetCard 2 := by
    ext s
    simp
  rw [← sum_filter,hu,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem pooled_eq (w : Table (r+2) n) (v z : Vec (Fin n)) :
    part w v z none = ((r+2).choose 2:ℕ) * residue w v z := by
  rw [part,row_none,Nat.add_sub_cancel,residue,← mul_assoc]
  congr 1
  change Matrices.polynomial (pooled w v) (front r) v z = _
  rw [Matrices.polynomial,Matrices.polynomial,mul_sum]
  exact sum_congr rfl fun x _ => mul_assoc _ _ _

theorem active_sum (h : Matrices.Data w v) (z : Vec (Fin n)) :
    ∑ s : Mask r, layer w v z s.val = ∑ k : Kind r, part w v z k := by
  simp only [layer_mask h z,sum_add_distrib,pair_count,Fintype.sum_option,pooled_eq]

theorem expansion (h : Matrices.Data w v) (z : Vec (Fin n)) :
    Laws.form w z = (value w v:ℂ) * herm v z ^ (r+2) + ∑ k : Kind r, part w v z k := by
  rw [form_expand w v,← active_sum h,mask_sum]
  have he : (value w v:ℂ) * herm v z ^ (r+2) =
      ∑ s : Finset (Fin (r+2)), if s = ∅ then (value w v:ℂ) * herm v z ^ (r+2) else 0 := by
    simp
  conv_rhs => lhs; rw [he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h0 : s = ∅
  · subst s
    simp [layer_empty h]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  rw [if_neg h0,zero_add]
  split
  · rfl
  · exact layer_single h z (by omega)

end Rows

end

end SteinerMatchings
