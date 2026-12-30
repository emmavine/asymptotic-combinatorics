module

public import SteinerMatchings.Rows.Free

@[expose] public section

/-! One index for the pooled diagonal and one for every remaining mask. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices

namespace Rows

variable {d n r : ℕ} {v z : Vec (Fin n)}

abbrev Mask (r : ℕ) := {s : Finset (Fin (r+2)) // 2 ≤ s.card}

abbrev Kind (r : ℕ) := Option (Mask r)

def row (w : Table (r+2) n) (v : Vec (Fin n)) : Kind r → Row (r+2) n
  | none => ⟨front r,pooled w v,card_pos.mp (by simp)⟩
  | some s =>
    if s.val.card = 2 then ⟨front r,off w v,card_pos.mp (by simp)⟩ else
      ⟨s.val,wide w v s.val,card_pos.mp (lt_of_lt_of_le (by decide) s.property)⟩

@[simp] theorem row_none (w : Table (r+2) n) (v : Vec (Fin n)) :
    (row w v none).mask.card = 2 := front_card _

@[simp] theorem row_some (w : Table (r+2) n) (v : Vec (Fin n)) (s : Mask r) :
    (row w v (some s)).mask.card = s.val.card := by
  rw [row]
  split <;> simp_all

theorem row_lower (w : Table (r+2) n) (v : Vec (Fin n)) (k : Kind r) :
    2 ≤ (row w v k).mask.card := by
  cases k with
  | none => simp
  | some s => rw [row_some]; exact s.property

theorem measure {w : Table (r+2) n} (h : Matrices.Data w v)
    {H a : ℝ} {N : ℕ} (ht : Faint (r+2) H (1-value w v)) (k : Kind r)
    (hg : k = none → a^6 ≤ N ∨ v = Laws.center n) :
    Exposure.Measure w N H a (row w v k).mask (row w v k).positive := by
  cases k with
  | none => exact h.diagonal ht (hg rfl)
  | some s =>
    rw [row]
    split
    · exact h.off_diagonal ht
    · rename_i hn
      have hh := s.property
      exact wide_measure h (s := s.val) (by omega) _ _ _

end Rows

end

end SteinerMatchings
