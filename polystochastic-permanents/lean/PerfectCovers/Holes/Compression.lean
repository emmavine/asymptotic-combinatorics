module

public import PerfectCovers.Holes.Restriction
public import NearTransversals.Reduction

@[expose] public section

/-! From a set of cells avoiding the holes to a diagonal on the retained points. -/

namespace PerfectCovers.Holes

open NearTransversals Finset
open scoped Classical

noncomputable section

variable {n m : ℕ} {D : Fin 3 → Finset (Fin n)} {L : Square n} {S : Finset (Cell n)}

theorem Numbering.code_card {E : Finset (Fin n)} (r : Numbering E m)
    (f : Cell n → Fin n) (hf : (S.image f).card = S.card)
    (he : ∀ c ∈ S, f c ∉ E) :
    (S.image fun c => r.code (f c)).card = S.card := by
  refine card_image_iff.mpr ?_
  intro a ha b hb hab
  exact card_image_iff.mp hf ha hb
    ((r.recover _ (he a ha)).symm.trans ((congrArg r.point hab).trans (r.recover _ (he b hb))))

namespace Compression

variable (r : ∀ i, Numbering (D i) m)

def encode (L : Square n) (c : Cell n) : Entry m :=
  ((r 0).code c.1, (r 1).code c.2, (r 2).code (L c.1 c.2))

def decode (t : Entry m) : Cell n := ((r 0).point t.1, (r 1).point t.2.1)

theorem decode_encode (ha : avoids L D S) (c : Cell n) (hc : c ∈ S) :
    decode r (encode r L c) = c := by
  exact Prod.ext ((r 0).recover _ (ha c hc).1) ((r 1).recover _ (ha c hc).2.1)

theorem decode_set (ha : avoids L D S) :
    (S.image (encode r L)).image (decode r) = S := by
  rw [image_image]
  exact (image_congr (g := id) (fun c hc => decode_encode r ha c hc)).trans (by simp)

theorem encode_card (ha : avoids L D S) :
    (S.image (encode r L)).card = S.card := by
  refine card_image_iff.mpr ?_
  intro a ha' b hb hab
  exact (decode_encode r ha _ ha').symm.trans
    ((congrArg (decode r) hab).trans (decode_encode r ha _ hb))

theorem diagonal (ha : avoids L D S) (hc : Compatible L S) :
    Diagonal (S.image (encode r L)) := by
  unfold Diagonal
  rw [encode_card r ha, image_image,image_image,image_image]
  exact ⟨(r 0).code_card Prod.fst hc.1 (fun c h => (ha c h).1),
    (r 1).code_card Prod.snd hc.2.1 (fun c h => (ha c h).2.1),
    (r 2).code_card (fun c => L c.1 c.2) hc.2.2 (fun c h => (ha c h).2.2)⟩

theorem good (ha : avoids L D S) (hs : S ∈ transversals L m) :
    S.image (encode r L) ∈ goodDiagonals (restrict r (graph L)) 1 m := by
  obtain ⟨hcard,hc⟩ := mem_transversals.mp hs
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,(encode_card r ha).trans hcard⟩,diagonal r ha hc⟩,?_⟩
  intro t ht
  obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy,hz⟩ := ha c hc
  simp only [restrict,encode,graph,(r 0).recover _ hx,(r 1).recover _ hy,(r 2).recover _ hz,
    if_true,one_mul,le_refl]

theorem inject (L : Square n) :
    latinHoles L D m ≤ (goodDiagonals (restrict r (graph L)) 1 m).card := by
  unfold latinHoles
  refine card_le_card_of_injOn (fun S => S.image (encode r L)) ?_ ?_
  · intro S h
    obtain ⟨hs,ha⟩ := mem_filter.mp h
    exact good r ha hs
  · intro S hs T ht heq
    exact (decode_set r (mem_filter.mp hs).2).symm.trans
      ((congrArg (fun U : Finset (Entry m) => U.image (decode r)) heq).trans
        (decode_set r (mem_filter.mp ht).2))

end Compression

theorem compress : Compress := by
  intro n d hd L hL D hD
  let r : ∀ i, Numbering (D i) (n-d) := fun i =>
    Numbering.of_card (Nat.sub_pos_of_lt hd) (by rw [hD i])
  exact ⟨restrict r (graph L),restrict_deficits r (graph_polystochastic hL) hD,
    Compression.inject r L⟩

end

end PerfectCovers.Holes
