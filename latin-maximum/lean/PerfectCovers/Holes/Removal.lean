module

public import PerfectCovers.Holes.Skeleton

@[expose] public section

/-! Deleting prescribed cells preserves injectivity and excludes all their coordinates. -/

namespace PerfectCovers.Holes

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n : ℕ} {S T : Finset (Cell n)} {L : Square n}

def removed (L : Square n) (S : Finset (Cell n)) : Fin 3 → Finset (Fin n) :=
  ![S.image Prod.fst, S.image Prod.snd, S.image (fun c => L c.1 c.2)]

theorem removed_card (h : Compatible L S) (i : Fin 3) : (removed L S i).card = S.card := by
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem projected_subset (hs : S ⊆ T) (f : Cell n → Fin n)
    (hf : (T.image f).card = T.card) : (S.image f).card = S.card :=
  card_image_iff.mpr ((card_image_iff.mp hf).mono (coe_subset.mpr hs))

theorem avoids_projection (hs : S ⊆ T) (f : Cell n → Fin n)
    (hf : (T.image f).card = T.card) {c : Cell n} (hc : c ∈ T \ S) : f c ∉ S.image f := by
  intro h
  obtain ⟨x,hx,hxc⟩ := mem_image.mp h
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hc
  exact hn ((card_image_iff.mp hf (hs hx) ht hxc) ▸ hx)

theorem remove_projection (hs : S ⊆ T) (ht : T ∈ transversals L n) :
    T \ S ∈ (transversals L (n-S.card)).filter (avoids L (removed L S)) := by
  obtain ⟨hc,hx,hy,hz⟩ := mem_transversals.mp ht
  have hh : T \ S ⊆ T := sdiff_subset
  refine mem_filter.mpr ⟨mem_transversals.mpr
    ⟨by rw [card_sdiff_of_subset hs,hc],projected_subset hh _ hx,
      projected_subset hh _ hy,projected_subset hh _ hz⟩,?_⟩
  intro c h
  exact ⟨avoids_projection hs Prod.fst hx h,avoids_projection hs Prod.snd hy h,
    avoids_projection hs (fun a => L a.1 a.2) hz h⟩

theorem remove_set : RemoveSet := by
  intro n L S h
  refine ⟨removed L S, removed_card h, ?_⟩
  unfold throughSet latinHoles
  refine card_le_card_of_injOn (fun T => T \ S) ?_ ?_
  · intro T ht
    obtain ⟨ht',hs⟩ := mem_filter.mp ht
    exact remove_projection hs ht'
  · intro T ht U hu he
    exact (sdiff_union_of_subset (mem_filter.mp ht).2).symm.trans
      ((congrArg (fun V => V ∪ S) he).trans (sdiff_union_of_subset (mem_filter.mp hu).2))

end

end PerfectCovers.Holes
