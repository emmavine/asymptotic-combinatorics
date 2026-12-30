module

public import SteinerMaxima.Shift.Capacity

@[expose] public section

/-! A bound obtained by exposing just the first two distinct positions. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Shift

variable {n : ℕ}

variable {P A U : ℝ} {H S : Site n} {u : Phase n} {F : Field n} {x y : Fin n}
  {l : List (Fin n)} {L : ℕ}

theorem first_two (h : Capacity P A 0 L F) (h' : Capacity P U 1 L F)
    (hp : 1 ≤ P) (ha : 0 ≤ A) (hu' : 0 ≤ U) (hu : ∀ i, ‖u i‖ ≤ 2)
    (hf : Fresh u F) (hc : Clear S (x :: y :: l)) (hl : l.length ≤ 2)
    (hL : H.card + S.card + (l.length+2) ≤ L) :
    cost P (act (D u) (x :: y :: l) F) H S ≤
      400 * ((loss u H x * loss u H y + (loss u H x+loss u H y)/P)*A + U/P^2) := by
  have he : x ≠ y := fun e => (List.nodup_cons.mp hc.1).1 (by simp [e])
  obtain ⟨hx,hx₀,hx₁⟩ := hc.split
  obtain ⟨hy,hy₀,hy₁⟩ := hx₀.split
  obtain ⟨hy',hy₂,hy₃⟩ := hx₁.split
  have hP : 0 < P := by linarith
  have hH := card_insert_le x H
  have hS := card_insert_of_notMem hx
  have hSy := card_insert_of_notMem hy
  have hSy' := card_insert_of_notMem hy'
  have step₀ (H' : Site n) (e : H' = H ∨ H' = insert x H) :
      cost P (act (D u) (y::l) F) H' S ≤
      2 * loss u H y * (100*A) + (2/P)*(100*A) := by
    have e₁ : H'.card ≤ H.card+1 := by rcases e with rfl|rfl <;> omega
    have e₂ : loss u H y = loss u H' y := by
      rcases e with rfl|rfl <;> simp [loss,he.symm]
    rw [e₂,act_cons,Module.End.mul_apply]
    apply cost_fresh hP (hu y) (hf.word l) hy
    · intro H'' e'
      have hY := card_insert_le y H'
      rcases e' with rfl|rfl <;> exact h.short hp ha hu hf hy₀ (by omega) (by omega) hl
    · exact h.short hp ha hu hf hy₁ (by omega) (by omega) hl
  have step₁ : cost P (act (D u) (y :: l) F) H (insert x S) ≤
      2 * loss u H y * (100*A) + (2/P)*(100*U) := by
    rw [act_cons,Module.End.mul_apply]
    apply cost_fresh hP (hu y) (hf.word l) hy'
    · intro H' e
      have hY := card_insert_le y H
      rcases e with rfl|rfl <;> exact h.short hp ha hu hf hy₂ (by omega) (by omega) hl
    · exact h'.short hp hu' hu hf hy₃ (by omega) (by omega) hl
  rw [act_cons,Module.End.mul_apply]
  refine (cost_fresh hP (hu x) (hf.word (y::l)) hx step₀ step₁).trans ?_
  exact le_of_eq (by field_simp; ring)

end Shift

end

end SteinerMaxima
