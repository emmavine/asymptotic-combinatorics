module

public import LatinPlexes.Pivot.Lower
public import LatinPlexes.Tensor.Copy

@[expose] public section

/-! A diagonal uses distinct slots in each fibre of its projection. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Pivot Tensor

namespace Fibres

variable {n r k : ℕ} {L : Square n} {D : Finset (Entry (r*n))}

theorem diagonal_iff {N : ℕ} (S : Finset (Entry N)) :
    Diagonal S ↔ ∀ i : Fin 3, Set.InjOn (axis i) (↑S : Set (Entry N)) := by
  unfold Diagonal
  simp only [card_image_iff]
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact ⟨h 0,h 1,h 2⟩

theorem mem_diag {N : ℕ} {S : Finset (Entry N)} :
    S ∈ diagonals N k ↔ S.card = k ∧ Diagonal S := by
  simp [diagonals]

theorem mem_lift : D ∈ lifted L r k ↔
    D.card = k ∧ Diagonal D ∧ ∀ e ∈ D, above L e := by
  rw [lifted,mem_filter,mem_diag,and_assoc]

theorem mem_simple : D ∈ simple L r k ↔ D ∈ lifted L r k ∧ Set.InjOn cell (↑D : Set (Entry (r*n))) := by
  rw [simple,mem_filter]

theorem base_axis {e : Entry (r*n)} (h : above L e) (i : Fin 3) :
    base (axis i e) = label L i (cell e) := by
  fin_cases i
  · rfl
  · rfl
  · exact Eq.symm h

def slots (e : Entry (r*n)) : Entry r :=
  (slot e.1,slot e.2.1,slot e.2.2)

def fibre (D : Finset (Entry (r*n))) (c : Cell n) : Finset (Entry (r*n)) :=
  D.filter fun e => cell e = c

theorem inj (h : D ∈ lifted L r k) (c : Cell n) (i : Fin 3) :
    Set.InjOn (fun e => slot (axis i e)) (↑(fibre D c) : Set (Entry (r*n))) := by
  obtain ⟨_,hd,ha⟩ := mem_lift.mp h
  intro e he f hf hs
  obtain ⟨he,hc⟩ := mem_filter.mp he
  obtain ⟨hf,hc'⟩ := mem_filter.mp hf
  refine (diagonal_iff D).mp hd i he hf (same ?_ hs)
  rw [base_axis (ha e he),base_axis (ha f hf),hc,hc']

theorem free (h : D ∈ lifted L r k) (c : Cell n) :
    Free (fibre D c) slots := ⟨inj h c 0,inj h c 1,inj h c 2⟩

end Fibres

end

end LatinPlexes
