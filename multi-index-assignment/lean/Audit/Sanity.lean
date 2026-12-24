module

public import MultiIndex.Main

/-!
# The definitions say what they should

Assignments are exactly the sets of cells which use every value of every index once; the least cost is computed by hand on
small cases; the costs have the exponential tail; the two theorems have no hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace MultiIndex

variable {k n : ℕ}

/-- `M` is a set of cells which uses every value of every index exactly once. -/
def IsPerfect (M : Finset (Cell k n)) : Prop :=
  (∀ i, ∃! e, e ∈ M ∧ e.1 = i) ∧ ∀ j i, ∃! e, e ∈ M ∧ e.2 j = i

/-- The sets of cells which use every value of every index exactly once are the sets of cells
of the families of `k - 1` permutations. -/
theorem isPerfect_iff (M : Finset (Cell k n)) :
    IsPerfect M ↔ ∃ σ : Assignment k n, M = univ.image (cell σ) := by
  constructor
  · rintro ⟨h1, h2⟩
    choose c hc hu using h1
    have hbij : ∀ j, Function.Bijective fun i => (c i).2 j := by
      intro j
      rw [← Finite.injective_iff_bijective]
      intro i i' h
      have := (h2 j ((c i').2 j)).unique ⟨(hc i).1, h⟩ ⟨(hc i').1, rfl⟩
      rw [← (hc i).2, ← (hc i').2, this]
    refine ⟨fun j => Equiv.ofBijective _ (hbij j), ?_⟩
    have hcell : ∀ i, cell (fun j => Equiv.ofBijective _ (hbij j)) i = c i := fun i =>
      Prod.ext (hc i).2.symm (by ext j; rfl)
    ext e
    simp only [mem_image, mem_univ, true_and, hcell]
    exact ⟨fun he => ⟨e.1, (hu e.1 e ⟨he, rfl⟩).symm⟩, fun ⟨i, hi⟩ => hi ▸ (hc i).1⟩
  · rintro ⟨σ, rfl⟩
    constructor
    · intro i
      refine ⟨cell σ i, ⟨mem_image_of_mem _ (mem_univ _), rfl⟩, ?_⟩
      rintro e ⟨he, rfl⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 he
      rfl
    · intro j i
      refine ⟨cell σ ((σ j).symm i), ⟨mem_image_of_mem _ (mem_univ _), by simp [cell]⟩, ?_⟩
      rintro e ⟨he, rfl⟩
      obtain ⟨i, -, rfl⟩ := mem_image.1 he
      simp [cell]

/-- `n = 1`: the only assignment is the single cell. -/
theorem minCost_one (w : Cell k 1 → ℝ) : minCost w = w (0, fun _ => 0) := by
  obtain ⟨σ, hσ⟩ := exists_minCost w
  rw [hσ, cost, Fin.sum_univ_one]
  exact congrArg w (Prod.ext (Subsingleton.elim _ _) (funext fun _ => Subsingleton.elim _ _))

/-- `k = 2`, `n = 2`: the cheaper of the two matchings. -/
theorem minCost_two_two (w : Cell 2 2 → ℝ) :
    minCost w = min (w (0, ![0]) + w (1, ![1])) (w (0, ![1]) + w (1, ![0])) := by
  have key : ∀ σ : Assignment 2 2, (cell σ 0 = (0, ![0]) ∧ cell σ 1 = (1, ![1])) ∨
      (cell σ 0 = (0, ![1]) ∧ cell σ 1 = (1, ![0])) := by decide
  refine le_antisymm (le_min ?_ ?_) ?_
  · have h : cell (k := 2) (fun _ => (1 : Equiv.Perm (Fin 2))) 0 = (0, ![0]) ∧
        cell (k := 2) (fun _ => (1 : Equiv.Perm (Fin 2))) 1 = (1, ![1]) := by decide
    simpa [cost, Fin.sum_univ_two, h.1, h.2] using minCost_le w fun _ => 1
  · have h : cell (k := 2) (fun _ => Equiv.swap (0 : Fin 2) 1) 0 = (0, ![1]) ∧
        cell (k := 2) (fun _ => Equiv.swap (0 : Fin 2) 1) 1 = (1, ![0]) := by decide
    simpa [cost, Fin.sum_univ_two, h.1, h.2] using minCost_le w fun _ => Equiv.swap 0 1
  · obtain ⟨σ, hσ⟩ := exists_minCost w
    rw [hσ, cost, Fin.sum_univ_two]
    rcases key σ with h | h <;> rw [h.1, h.2]
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- `k = 3`, `n = 2`: the cheapest of the four assignments. -/
theorem minCost_three_two (w : Cell 3 2 → ℝ) :
    minCost w = min (min (w (0, ![0, 0]) + w (1, ![1, 1])) (w (0, ![0, 1]) + w (1, ![1, 0])))
      (min (w (0, ![1, 0]) + w (1, ![0, 1])) (w (0, ![1, 1]) + w (1, ![0, 0]))) := by
  have key : ∀ σ : Assignment 3 2, (cell σ 0 = (0, ![0, 0]) ∧ cell σ 1 = (1, ![1, 1])) ∨
      (cell σ 0 = (0, ![0, 1]) ∧ cell σ 1 = (1, ![1, 0])) ∨
      (cell σ 0 = (0, ![1, 0]) ∧ cell σ 1 = (1, ![0, 1])) ∨
      (cell σ 0 = (0, ![1, 1]) ∧ cell σ 1 = (1, ![0, 0])) := by decide
  have ex : ∀ a b : Fin 2, ∃ σ : Assignment 3 2,
      cell σ 0 = (0, ![a, b]) ∧ cell σ 1 = (1, ![1 - a, 1 - b]) := by decide
  have up : ∀ a b : Fin 2, minCost w ≤ w (0, ![a, b]) + w (1, ![1 - a, 1 - b]) := by
    intro a b
    obtain ⟨σ, h1, h2⟩ := ex a b
    simpa [cost, Fin.sum_univ_two, h1, h2] using minCost_le w σ
  refine le_antisymm (le_min (le_min (up 0 0) (up 0 1)) (le_min (up 1 0) (up 1 1))) ?_
  obtain ⟨σ, hσ⟩ := exists_minCost w
  rw [hσ, cost, Fin.sum_univ_two]
  rcases key σ with h | h | h | h <;> rw [h.1, h.2] <;> simp

/-- Each cost has the exponential law of mean one. -/
theorem cost_tail (e : Cell k n) {t : ℝ} (ht : 0 ≤ t) :
    (costLaw k n).real {w | t < w e} = Real.exp (-t) := by
  have h := measurePreserving_eval (fun _ : Cell k n => expMeasure 1) e
  have h' := h.measure_preimage (measurableSet_Ioi (a := t)).nullMeasurableSet
  rw [← exp_Ioi ht, measureReal_def, measureReal_def, ← h']
  rfl

/-- There is at least one assignment, so the infimum in `minCost` is never a default value. -/
theorem nonempty_assignment : Nonempty (Assignment k n) := inferInstance

end MultiIndex
