module

public import BlockLaws.Examples.Statement

/-! # Ternary relations with unique completion of each pair -/

@[expose] public section

namespace BlockLaws.Examples

noncomputable section

abbrev Ternary (n : ℕ) := Fin n → Fin n → Fin n → Prop

variable {n : ℕ}

def indicator (R : Ternary n) : Array3 n 1 := by
  classical
  exact fun x y z _ => if R x y z then 1 else 0

/-- Each pair of coordinates determines the remaining letter. -/
structure Determined (R : Ternary n) : Prop where
  xy : ∀ x y, ∃! z, R x y z
  xz : ∀ x z, ∃! y, R x y z
  yz : ∀ y z, ∃! x, R x y z

variable {R : Ternary n}

def Determined.square (h : Determined R) : Square n :=
  fun x y => (h.xy x y).exists.choose

theorem Determined.square_eq (h : Determined R) (x y z : Fin n) :
    h.square x y = z ↔ R x y z := by
  have ha : R x y (h.square x y) := (h.xy x y).exists.choose_spec
  exact ⟨fun he => he ▸ ha, fun hz => (h.xy x y).unique ha hz⟩

theorem Determined.latin (h : Determined R) : Latin h.square := by
  constructor
  · intro x
    rw [Function.bijective_iff_existsUnique]
    intro z
    simp only [h.square_eq]
    exact h.xz x z
  · intro y
    rw [Function.bijective_iff_existsUnique]
    intro z
    simp only [h.square_eq]
    exact h.yz y z

theorem Determined.incidence_eq (h : Determined R) :
    indicator R = incidence h.square := by
  classical
  funext x y z d
  simp only [indicator, incidence, h.square_eq]

theorem Determined.encoded (h : Determined R) : Encoded (indicator R) :=
  ⟨h.square, h.latin, h.incidence_eq⟩

end
end BlockLaws.Examples
