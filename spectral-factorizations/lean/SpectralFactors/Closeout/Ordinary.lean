module

public import SpectralFactors.Closeout.Parts

@[expose] public section

/-! The effective cuts and the regular ordinary pieces. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}

lemma cut_inner (hg : Simple G) (A : Finset V) (b : V → Bool) :
    cut (Core.inner G A) (Rows.effective A b) = apart (Core.inner G A) b := by
  rw [Core.parts hg,Bits.cut_union,internal_cuts (hg.induced A) (.inl (induced_carried _ _)),
    internal_cuts (hg.induced (univ \ A)) (.inr (induced_carried _ _))]
  exact (Bits.cut_union _ _ _).symm

lemma cut_ordinary (h : Input f B U P) (i : I) :
    cut (U i) (Rows.effective f.A (B i)) = U i := by
  have hh : U i ⊆ apart (Core.inner G f.A) (B i) :=
    (h.internal.allowed i).trans (cut_mono f.subF _)
  rw [← cut_inner f.simple] at hh
  exact cut_inherit (cut_twice _ _) hh

lemma cut_crossing (f : Zero.Frame G R d) (b : V → Bool) {H : Edges V}
    (hh : H ⊆ same f.H b) : cut H (Rows.effective f.A b) = H := by
  rw [← cross_cuts (f.simple.sub f.subH) (cut_twice G f.A)] at hh
  exact cut_inherit (cut_twice _ _) hh

lemma cut_zero (f : Zero.Frame G R d) :
    cut (f.Z ∪ f.J) (Rows.effective f.A f.b) = f.Z ∪ f.J := by
  have hz : f.Z ⊆ apart (Core.inner G f.A) f.b :=
    union_subset (f.left.eligible.trans (cut_mono (Core.inside_left f.simple f.A) _))
      (f.right.eligible.trans (cut_mono (Core.inside_right f.simple f.A) _))
  rw [← cut_inner f.simple] at hz
  rw [Bits.cut_union,cut_inherit (cut_twice _ _) hz,cut_crossing f f.b (H:=f.J) (Subset.refl _)]

def ordinary (U D K : I → Edges V) (i : I) := U i ∪ (D i ∪ K i)

lemma crossing_sub (h : Input f B U P) (ha : Adjusted f B U P D) (hk : Routed f U P D K)
    (i : I) : D i ∪ K i ⊆ same f.H (B i) :=
  union_subset (ha.eligible.allowed i) ((hk.inside i).trans ((tail_valid h).allowed i))

lemma crossing_in (h : Input f B U P) (ha : Adjusted f B U P D) (hk : Routed f U P D K)
    (i : I) : D i ∪ K i ⊆ f.H :=
  (crossing_sub h ha hk i).trans (same_sub _ _)

lemma ordinary_in (h : Input f B U P) (ha : Adjusted f B U P D) (hk : Routed f U P D K)
    (i : I) : ordinary U D K i ⊆ G :=
  union_subset ((h.internal.sub i).trans f.inF) ((crossing_in h ha hk i).trans f.subH)

lemma split_ordinary (h : Input f B U P) (ha : Adjusted f B U P D) (hk : Routed f U P D K)
    (i j : I) : Disjoint (U i) (D j ∪ K j) :=
  (distinct f).mono (h.internal.sub i) (crossing_in h ha hk j)

lemma split_crossing (ha : Adjusted f B U P D) (hk : Routed f U P D K)
    (i j : I) : Disjoint (D i) (K j) :=
  f.splitH.symm.mono (ha.eligible.sub i) ((hk.inside j).trans inter_subset_left)

lemma ordinary_disjoint (h : Input f B U P) (ha : Adjusted f B U P D)
    (hk : Routed f U P D K) (i j : I) (hij : i ≠ j) :
    Disjoint (ordinary U D K i) (ordinary U D K j) := by
  have hK := (disjoint_of_valid (tail_valid h) hij).mono (hk.inside i) (hk.inside j)
  have hc : Disjoint (D i ∪ K i) (D j ∪ K j) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨disjoint_of_valid ha.eligible hij,split_crossing ha hk i j⟩,
      disjoint_union_right.mpr ⟨(split_crossing ha hk j i).symm,hK⟩⟩
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨disjoint_of_valid h.internal hij,split_ordinary h ha hk i j⟩,
      disjoint_union_right.mpr ⟨(split_ordinary h ha hk j i).symm,hc⟩⟩

lemma ordinary_piece (h : Input f B U P) (ha : Adjusted f B U P D)
    (hk : Routed f U P D K) (i : I) : Bipartite.Piece (ordinary U D K i) f.r := by
  constructor
  · intro x
    rw [ordinary,deg_add (split_ordinary h ha hk i i),deg_add (split_crossing ha hk i i)]
    have hh := hk.degrees i x
    unfold need valence at hh
    omega
  refine ⟨Rows.effective f.A (B i),?_⟩
  rw [ordinary,Bits.cut_union,cut_ordinary h,cut_crossing f (B i) (crossing_sub h ha hk i)]
end

end SpectralFactors.Closeout
