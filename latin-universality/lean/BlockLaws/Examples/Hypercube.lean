module

public import BlockLaws.Examples.Statement

/-! # Two-dimensional sections of Latin hypercubes -/

@[expose] public section

namespace BlockLaws.Examples

open Function

variable {m n : ℕ}

def LatinHypercube (F : (Fin m → Fin n) → Fin n) : Prop :=
  ∀ (i : Fin m) (p : Fin m → Fin n), Bijective (fun x => F (update p i x))

/-- Fix all arguments except the two chosen axes. -/
def section₂ (F : (Fin m → Fin n) → Fin n) (i j : Fin m) (p : Fin m → Fin n) :
    Square n :=
  fun x y => F (update (update p i x) j y)

theorem LatinHypercube.latin {F : (Fin m → Fin n) → Fin n} (h : LatinHypercube F)
    {i j : Fin m} (hij : i ≠ j) (p : Fin m → Fin n) :
    Latin (section₂ F i j p) := by
  refine ⟨fun x => h j (update p i x), ?_⟩
  intro y
  simp only [section₂, update_comm hij]
  exact h i (update p j y)

theorem LatinHypercube.encoded {F : (Fin m → Fin n) → Fin n} (h : LatinHypercube F)
    {i j : Fin m} (hij : i ≠ j) (p : Fin m → Fin n) :
    Encoded (incidence (section₂ F i j p)) :=
  ⟨_, h.latin hij p, rfl⟩

end BlockLaws.Examples
