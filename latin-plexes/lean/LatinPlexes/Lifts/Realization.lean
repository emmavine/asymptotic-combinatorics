module

public import LatinPlexes.Lifts.Assignments

@[expose] public section

/-! Realizing each assignment as a simple diagonal with fixed projection. -/

namespace LatinPlexes.Lifts

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Entry Diagonal)
open LatinPlexes.Fibres LatinPlexes.Tensor

variable {n r k : ℕ} {L : Square n} {S : Finset (Cell n)} {D : Finset (Entry (r*n))}

def triple (f : Assignment L r S) (c : ↥S) : Entry (r*n) :=
  (coordinate f c 0,coordinate f c 1,coordinate f c 2)

theorem triple_axis (f : Assignment L r S) (c : ↥S) (i : Fin 3) :
    axis i (triple f c) = coordinate f c i := by
  fin_cases i <;> rfl

theorem triple_cell (f : Assignment L r S) (c : ↥S) : cell (triple f c) = c := by
  simp only [cell,triple,coordinate_base]
  rfl

theorem triple_above (f : Assignment L r S) (c : ↥S) : above L (triple f c) := by
  simp only [above,triple,coordinate_base]
  rfl

theorem triple_injective (f : Assignment L r S) : Function.Injective (triple f) := by
  intro c d h
  exact Subtype.ext (by rw [← triple_cell f c,← triple_cell f d,h])

def realization (f : Assignment L r S) : Finset (Entry (r*n)) := univ.image (triple f)

theorem mem_realization {f : Assignment L r S} {e : Entry (r*n)} :
    e ∈ realization f ↔ ∃ c : ↥S, triple f c = e := by
  simp [realization]

theorem projected (f : Assignment L r S) : (realization f).image cell = S := by
  ext c
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨d,rfl⟩ := mem_realization.mp he
    rw [triple_cell]
    exact d.property
  · intro h
    let d : ↥S := ⟨c,h⟩
    exact mem_image.mpr ⟨triple f d,mem_realization.mpr ⟨d,rfl⟩,triple_cell f d⟩

theorem size (f : Assignment L r S) : (realization f).card = S.card := by
  rw [realization,card_image_of_injective _ (triple_injective f),card_univ,Fintype.card_coe]

theorem diagonal (f : Assignment L r S) : Diagonal (realization f) := by
  apply (diagonal_iff _).mpr
  intro i e he e' he' h
  obtain ⟨c,rfl⟩ := mem_realization.mp he
  obtain ⟨d,rfl⟩ := mem_realization.mp he'
  rw [triple_axis,triple_axis] at h
  rw [coordinate_injective f i h]

theorem realized_simple (f : Assignment L r S) (hs : S.card = k) :
    realization f ∈ simple L r k := by
  refine mem_simple.mpr ⟨mem_lift.mpr ⟨(size f).trans hs,diagonal f,?_⟩,?_⟩
  · intro e he
    obtain ⟨c,rfl⟩ := mem_realization.mp he
    exact triple_above f c
  · apply card_image_iff.mp
    rw [projected,size]

theorem realization_injective :
    Function.Injective (realization (L := L) (r := r) (S := S)) := by
  intro f g h
  have he (c : ↥S) : triple f c = triple g c := by
    have hm : triple f c ∈ realization g :=
      h ▸ (show triple f c ∈ realization f from mem_realization.mpr ⟨c,rfl⟩)
    obtain ⟨d,hd⟩ := mem_realization.mp hm
    have hc : d = c := Subtype.ext (by rw [← triple_cell g d,hd,triple_cell])
    exact hd.symm.trans (congrArg (triple g) hc)
  funext i x
  apply Function.Embedding.ext
  intro z
  rw [← slot_forget f z,← slot_forget g z,← triple_axis,← triple_axis,he]

end

end LatinPlexes.Lifts
