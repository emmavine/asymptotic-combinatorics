module

public import SpectralFactors.Bipartite.Statement

@[expose] public section

/-! Finite types for colorings and their independent choices. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

variable {V I : Type} {G : Edges V} {d : ℕ}

abbrev Coloring (G : Edges V) (d : ℕ) :=
  {F : Fin d → Edges V // Factorization G d F}

@[simp] lemma coloring_card [Fintype V] (G : Edges V) (d : ℕ) :
    Fintype.card (Coloring G d) = col G d := by
  rw [Fintype.card_subtype]
  rfl

lemma coloring_union (T : Coloring G d) :
    univ.biUnion T.val = G := by
  ext e
  constructor
  · intro he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact (T.property.1 i).1 hi
  · intro he
    obtain ⟨i,hi,_⟩ := T.property.2 e he
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩

lemma sigma_sum {X : Type} (s : Finset X) (F : X → Type)
    [∀ x, Fintype (F x)] :
    Fintype.card (Σ x : ↥s, F x.val) = ∑ x ∈ s, Fintype.card (F x) := by
  rw [Fintype.card_sigma]
  simpa only [Finset.attach_eq_univ] using Finset.sum_attach s (fun x => Fintype.card (F x))

abbrev Palettes (F : I → Edges V) (r : I → ℕ) :=
  ∀ i, Coloring (F i) (r i)

lemma palette_card [Fintype V] [Fintype I] (F : I → Edges V) (r : I → ℕ) :
    Fintype.card (Palettes F r) = ∏ i, col (F i) (r i) := by
  rw [Fintype.card_pi]
  simp only [coloring_card]

end

end SpectralFactors.Bipartite
