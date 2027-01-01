module

public import BlockLaws.Examples.Encoding

/-! # A Latin square from a one-factorization of the complete graph -/

@[expose] public section

namespace BlockLaws.Examples

noncomputable section

/-- Each colour is a perfect matching of the n+1 vertices, and every edge
belongs to exactly one colour. The distinguished vertex is none. -/
structure OneFactorization (n : ℕ) where
  factor : Fin n → Option (Fin n) → Option (Fin n) → Prop
  symmetric : ∀ c v w, factor c v w → factor c w v
  loopless : ∀ c v, ¬ factor c v v
  perfect : ∀ c v, ∃! w, factor c v w
  partition : ∀ v w, v ≠ w → ∃! c, factor c v w

variable {n : ℕ}

/-- The diagonal position in row x stands for the edge to the deleted vertex. -/
def neighbor (x y : Fin n) : Option (Fin n) := if x = y then none else some y

theorem neighbor_ne (x y : Fin n) : some x ≠ neighbor x y := by
  by_cases h : x = y <;> simp [neighbor, h]

theorem neighbor_injective (x : Fin n) : Function.Injective (neighbor x) := by
  intro y z h
  by_cases hy : x = y <;> by_cases hz : x = z <;> simp [neighbor, hy, hz] at h <;> grind

theorem neighbor_covers (x : Fin n) (w : Option (Fin n)) (hw : some x ≠ w) :
    ∃ y, neighbor x y = w := by
  cases w with
  | none => exact ⟨x, by simp [neighbor]⟩
  | some y =>
    have h : x ≠ y := fun he => hw (congrArg some he)
    exact ⟨y, by simp [neighbor, h]⟩

def OneFactorization.relation (F : OneFactorization n) : Ternary n :=
  fun x y c => F.factor c (some x) (neighbor x y)

theorem OneFactorization.diagonal (F : OneFactorization n) (x c : Fin n) :
    F.relation x x c ↔ F.factor c (some x) none := by
  simp [relation, neighbor]

theorem OneFactorization.off_diagonal (F : OneFactorization n) {x y : Fin n}
    (h : x ≠ y) (c : Fin n) : F.relation x y c ↔ F.factor c (some x) (some y) := by
  simp [relation, neighbor, h]

theorem OneFactorization.swap (F : OneFactorization n) (x y c : Fin n) :
    F.relation x y c ↔ F.relation y x c := by
  by_cases h : x = y
  · subst y
    rfl
  · rw [F.off_diagonal h, F.off_diagonal (Ne.symm h)]
    exact ⟨F.symmetric c _ _, F.symmetric c _ _⟩

theorem OneFactorization.row (F : OneFactorization n) (x c : Fin n) :
    ∃! y, F.relation x y c := by
  obtain ⟨w, hw, hu⟩ := F.perfect c (some x)
  have hne : some x ≠ w := fun he => F.loopless c (some x) (he.symm ▸ hw)
  obtain ⟨y, rfl⟩ := neighbor_covers x w hne
  exact ⟨y, hw, fun z hz => neighbor_injective x (hu _ hz)⟩

theorem OneFactorization.determined (F : OneFactorization n) :
    Determined F.relation := by
  refine ⟨fun x y => F.partition _ _ (neighbor_ne x y), F.row, ?_⟩
  intro y c
  simpa only [F.swap y] using F.row y c

theorem OneFactorization.encoded (F : OneFactorization n) :
    Encoded (indicator F.relation) :=
  F.determined.encoded

end
end BlockLaws.Examples
