module

public import SpectralFactors.Closeout.Closed

@[expose] public section

/-! The four disjoint pieces and incidence counts of indexed partitions. -/

namespace SpectralFactors.Closeout

open Finset Real
open scoped Classical

noncomputable section

open Scale Bits

variable {V I : Type} [Fintype V] [Fintype I] {G : Edges V} {R d : ℕ}
    {f : Zero.Frame G R d} {B : I → V → Bool} {U P D K : I → Edges V}
    {i j : I} {a v w : Bool} {x y : V} {e : Finset V}

lemma parts (f : Zero.Frame G R d) : f.F ∪ f.Z = Core.inner G f.A := by
  have hx : f.X ∪ f.L = induced G f.A := sdiff_union_of_subset f.subL
  have hy : f.Y ∪ f.M = induced G f.B := sdiff_union_of_subset f.subM
  calc
    _ = (f.X ∪ f.L) ∪ (f.Y ∪ f.M) := by
      unfold Zero.Frame.F Zero.Frame.Z
      ext
      simp only [mem_union]
      tauto
    _ = _ := by rw [hx,hy,Core.parts f.simple]; rfl

lemma apart_parts (f : Zero.Frame G R d) : Disjoint f.F f.Z := by
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨sdiff_disjoint,f.disj.mono f.subX f.subM⟩,
    disjoint_union_right.mpr ⟨f.disj.symm.mono f.subY f.subL,sdiff_disjoint⟩⟩

lemma distinct (f : Zero.Frame G R d) : Disjoint f.F f.H :=
  (Core.no_cross G f.A).mono f.subF (Subset.refl _)

lemma edge_cases (f : Zero.Frame G R d) (he : e ∈ G) :
    e ∈ f.F ∨ e ∈ f.Z ∨ e ∈ f.D ∨ e ∈ f.J := by
  by_cases hh : e ∈ f.H
  · rw [← f.coverH,mem_union] at hh
    tauto
  have hi : e ∈ Core.inner G f.A := mem_sdiff.mpr ⟨he,hh⟩
  rw [← parts f,mem_union] at hi
  tauto

lemma degree_parts (f : Zero.Frame G R d) (x : V) :
    deg f.F x + deg f.Z x + (deg f.J x + deg f.D x) = d := by
  rw [← deg_add (apart_parts f),parts,← deg_add f.splitH,f.coverH]
  exact f.base.deg_base x

lemma disjoint_of_valid {W : I → Edges V} (h : Transfer.Valid G W P) (hij : i ≠ j) :
    Disjoint (P i) (P j) :=
  disjoint_left.mpr fun e hi hj => hij (h.unique i j e hi hj)

lemma restrict_valid {W : I → Edges V} {H : Edges V} (h : Transfer.Valid G W P)
    (hs : H ⊆ G) : Transfer.Valid H W (fun i => H ∩ P i) := by
  refine ⟨fun _ => inter_subset_left,fun i => inter_subset_right.trans (h.allowed i),?_,?_⟩
  · intro e he
    obtain ⟨i,hi⟩ := h.cover e (hs he)
    exact ⟨i,mem_inter.mpr ⟨he,hi⟩⟩
  exact fun i j e hi hj => h.unique i j e (mem_inter.mp hi).2 (mem_inter.mp hj).2

lemma degree_union (h : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (x : V) :
    deg (univ.biUnion P) x = ∑ i, deg (P i) x := by
  have hs : starAt (univ.biUnion P) x = univ.biUnion fun i => starAt (P i) x := by
    ext e
    simp [and_comm,and_left_comm]
  rw [deg,hs,card_biUnion]
  · rfl
  intro i _ j _ hij
  exact (h i j hij).mono (star_sub _ _) (star_sub _ _)

lemma partition_valence {W : I → Edges V} (h : Transfer.Valid G W P) (x : V) :
    (∑ i, valence (P i) x) = valence G x := by
  have he : G = univ.biUnion P := by
    ext e
    simp only [mem_biUnion,mem_univ,true_and]
    exact ⟨h.cover e,fun ⟨i,hi⟩ => h.sub i hi⟩
  rw [he,valence,degree_union (fun _ _ hij => disjoint_of_valid h hij),Nat.cast_sum]
  rfl

lemma original_valid (h : Input f B U P) : Eligible f B (original f P) :=
  restrict_valid h.cross f.subD

lemma tail_valid (h : Input f B U P) : Transfer.Valid f.J
    (fun i => same f.H (B i)) (tail f P) :=
  restrict_valid h.cross f.subJ

lemma tail_stable (h : Input f B U P) (i : I) (a v : Bool) :
    Stable (tail f P i) (cell f B i a v) :=
  cell_stable f (B i) inter_subset_left (inter_subset_right.trans (h.cross.allowed i)) a v
end

end SpectralFactors.Closeout
