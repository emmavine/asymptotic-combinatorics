module

public import HyperTours.Join.Cycle

/-!
# Adjacency in `Q (d + b)` split into a horizontal and a vertical part
-/

@[expose] public section

open Finset

namespace HyperTours
namespace Join

variable {d b : ℕ}

lemma append_inj {u u' : Cube d} {y y' : Cube b} :
    (Fin.append u y : Cube (d + b)) = Fin.append u' y' ↔ u = u' ∧ y = y' := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · simpa using congrFun h (Fin.castAdd b i)
    · simpa using congrFun h (Fin.natAdd d i)
  · rintro ⟨rfl, rfl⟩; rfl

lemma exists_append (x : Cube (d + b)) : ∃ (u : Cube d) (y : Cube b), x = Fin.append u y :=
  ⟨fun i => x (Fin.castAdd b i), fun i => x (Fin.natAdd d i), by
    exact (Fin.append_castAdd_natAdd).symm⟩

lemma dist_append (u u' : Cube d) (y y' : Cube b) :
    #{i : Fin (d + b) | (Fin.append u y : Cube (d + b)) i ≠ (Fin.append u' y' : Cube (d + b)) i}
      = #{i | u i ≠ u' i} + #{i | y i ≠ y' i} := by
  simp only [card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma adj_horizontal (u u' : Cube d) (y : Cube b) :
    (Q (d + b)).Adj (Fin.append u y) (Fin.append u' y) ↔ (Q d).Adj u u' := by
  change _ = 1 ↔ _ = 1
  rw [dist_append]
  simp

lemma adj_vertical (u : Cube d) (y z : Cube b) :
    (Q (d + b)).Adj (Fin.append u y) (Fin.append u z) ↔ (Q b).Adj y z := by
  change _ = 1 ↔ _ = 1
  rw [dist_append]
  simp

end Join
end HyperTours
