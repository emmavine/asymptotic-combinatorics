module

public import BlockLaws.Examples.Encoding

/-! # The six orders of each Steiner triple, with the diagonal added -/

@[expose] public section

namespace BlockLaws.Examples

open Finset
noncomputable section

/-- Distinct points are contained together in exactly one three-element block. -/
structure SteinerTripleSystem (n : ℕ) where
  triples : Finset (Finset (Fin n))
  three : ∀ B ∈ triples, B.card = 3
  pair : ∀ x y, x ≠ y → ∃! B, B ∈ triples ∧ x ∈ B ∧ y ∈ B

variable {n : ℕ}

def SteinerTripleSystem.relation (S : SteinerTripleSystem n) : Ternary n :=
  fun x y z => (x = y ∧ y = z) ∨ {x, y, z} ∈ S.triples

theorem SteinerTripleSystem.swap_first (S : SteinerTripleSystem n) (x y z : Fin n) :
    S.relation x y z ↔ S.relation y x z := by
  rw [relation, relation, Finset.insert_comm x y]
  grind

theorem SteinerTripleSystem.swap_last (S : SteinerTripleSystem n) (x y z : Fin n) :
    S.relation x y z ↔ S.relation x z y := by
  rw [relation, relation, Finset.pair_comm y z]
  grind

/-- With distinct inputs, deleting them from their unique block leaves one point. -/
theorem SteinerTripleSystem.complete (S : SteinerTripleSystem n) (x y : Fin n) :
    ∃! z, S.relation x y z := by
  by_cases h : x = y
  · subst y
    refine ⟨x, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro z (⟨_, hz⟩ | hz)
    · exact hz.symm
    · exact ((card_triple_eq_three_iff.mp (S.three _ hz)).1 rfl).elim
  obtain ⟨B, ⟨hB, hx, hy⟩, hu⟩ := S.pair x y h
  have hy' : y ∈ B.erase x := mem_erase.mpr ⟨Ne.symm h, hy⟩
  have hc : ((B.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem hy', card_erase_of_mem hx, S.three B hB]
  obtain ⟨z, hz⟩ := card_eq_one.mp hc
  have hxyz : ({x, y, z} : Finset (Fin n)) = B := by
    rw [← hz, insert_erase hy', insert_erase hx]
  refine ⟨z, Or.inr (hxyz.symm ▸ hB), ?_⟩
  rintro w (⟨hxy, _⟩ | hw)
  · exact (h hxy).elim
  have hxyw : ({x, y, w} : Finset (Fin n)) = B := hu _ ⟨hw, by simp, by simp⟩
  obtain ⟨_, hxw, hyw⟩ := card_triple_eq_three_iff.mp (S.three _ hw)
  have hwB : w ∈ B := by rw [← hxyw]; simp
  have hmem : w ∈ (B.erase x).erase y :=
    mem_erase.mpr ⟨hyw.symm, mem_erase.mpr ⟨hxw.symm, hwB⟩⟩
  rw [hz] at hmem
  exact mem_singleton.mp hmem

theorem SteinerTripleSystem.determined (S : SteinerTripleSystem n) :
    Determined S.relation := by
  refine ⟨S.complete, ?_, ?_⟩
  · intro x z
    simpa only [S.swap_last x z] using S.complete x z
  · intro y z
    have h : ∀ x, S.relation y z x ↔ S.relation x y z :=
      fun x => (S.swap_last y z x).trans (S.swap_first y x z)
    simpa only [h] using S.complete y z

theorem SteinerTripleSystem.encoded (S : SteinerTripleSystem n) :
    Encoded (indicator S.relation) :=
  S.determined.encoded

end
end BlockLaws.Examples
