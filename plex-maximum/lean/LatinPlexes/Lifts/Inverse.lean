module

public import LatinPlexes.Lifts.Realization

@[expose] public section

/-! Reading the slots of the unique triple above each cell. -/

namespace LatinPlexes.Lifts

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Entry Diagonal)
open LatinPlexes.Fibres LatinPlexes.Tensor

variable {n r k : ℕ} {L : Square n} {S : Finset (Cell n)} {D : Finset (Entry (r*n))}

theorem axis_ext {N : ℕ} {e d : Entry N} (h : ∀ i, axis i e = axis i d) : e = d :=
  Prod.ext (h 0) (Prod.ext (h 1) (h 2))

theorem read_injective (hd : D ∈ lifted L r k) (F : ↥S → Entry (r*n))
    (hf : ∀ c, F c ∈ D) (hc : ∀ c, cell (F c) = c) (i : Fin 3) (x : Fin n) :
    Function.Injective fun z : Incidence L S i x => slot (axis i (F (forget z))) := by
  obtain ⟨_,hg,ha⟩ := mem_lift.mp hd
  have hb (z : Incidence L S i x) : base (axis i (F (forget z))) = x := by
    rw [base_axis (ha _ (hf _)),hc,label_forget]
  intro z w h
  have he : F (forget z) = F (forget w) := (diagonal_iff D).mp hg i (hf _) (hf _)
    (Tensor.same ((hb z).trans (hb w).symm) h)
  apply Subtype.ext
  change (forget z).val = (forget w).val
  rw [← hc (forget z),he,hc]

theorem realization_surj (hd : D ∈ simple L r k) (hs : D.image cell = S) :
    ∃ f : Assignment L r S, realization f = D := by
  obtain ⟨hl,hi⟩ := mem_simple.mp hd
  have hex (c : ↥S) : ∃ e ∈ D, cell e = c :=
    mem_image.mp (show c.val ∈ D.image cell by rw [hs]; exact c.property)
  choose F hf hc using hex
  let f : Assignment L r S := fun i x =>
    ⟨fun z => slot (axis i (F (forget z))), read_injective hl F hf hc i x⟩
  have he (c : ↥S) : triple f c = F c := by
    refine axis_ext fun i => ?_
    rw [triple_axis]
    apply Tensor.same
    · rw [coordinate_base,base_axis ((mem_lift.mp hl).2.2 _ (hf _)),hc]
    · rw [coordinate_slot f c (i := i) rfl]
      rfl
  refine ⟨f,eq_of_subset_of_card_le ?_ ?_⟩
  · intro e hm
    obtain ⟨c,rfl⟩ := mem_realization.mp hm
    rw [he]
    exact hf _
  · rw [size,← hs,card_image_iff.mpr hi]

theorem projection_mem (hd : D ∈ simple L r k) : D.image cell ∈ plexes L r k := by
  obtain ⟨f,hf⟩ := realization_surj hd rfl
  obtain ⟨hl,hi⟩ := mem_simple.mp hd
  exact Upper.mem.mpr ⟨(card_image_iff.mpr hi).trans (mem_lift.mp hl).1,bounded f⟩

theorem fiber_card (hs : S.card = k) :
    ((simple L r k).filter (fun D => D.image cell = S)).card = Fintype.card (Assignment L r S) := by
  have he : (simple L r k).filter (fun D => D.image cell = S) =
      univ.image (realization (L := L) (r := r) (S := S)) := by
    ext D
    constructor
    · intro hd
      obtain ⟨hd,hp⟩ := mem_filter.mp hd
      obtain ⟨f,hf⟩ := realization_surj hd hp
      exact mem_image.mpr ⟨f,mem_univ _,hf⟩
    · intro hd
      obtain ⟨f,_,rfl⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨realized_simple f hs,projected f⟩
  rw [he,card_image_of_injective _ realization_injective,card_univ]

end

end LatinPlexes.Lifts
