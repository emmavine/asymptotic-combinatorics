module

public import SpectralFactors.Bipartite.Statement

@[expose] public section

/-! The bipartite relation across a cut restricted to a finite set. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {G : Edges V} {U A B : Finset V} {x y : V} {r : ℕ}

/-- The two disjoint classes of the prescribed cut inside the support. -/
def left (U A : Finset V) := U ∩ A
def right (U A : Finset V) := U \ A

lemma left_mem (x : ↥(left U A)) : x.val ∈ U ∧ x.val ∈ A :=
  mem_inter.mp x.property

lemma right_mem (y : ↥(right U A)) : y.val ∈ U ∧ y.val ∉ A :=
  mem_sdiff.mp y.property

lemma split_vertex (A : Finset V) (hx : x ∈ U) :
    x ∈ left U A ∨ x ∈ right U A := by
  by_cases ha : x ∈ A
  · exact Or.inl (mem_inter.mpr ⟨hx,ha⟩)
  · exact Or.inr (mem_sdiff.mpr ⟨hx,ha⟩)

lemma classes_disjoint (U A : Finset V) : Disjoint (left U A) (right U A) := by
  exact disjoint_left.mpr fun _ hl hr => (mem_sdiff.mp hr).2 (mem_inter.mp hl).2

lemma classes_card (U A : Finset V) : (left U A).card + (right U A).card = U.card := by
  rw [← card_union_of_disjoint (classes_disjoint U A)]
  exact congrArg card (by rw [left,right,union_comm,sdiff_union_inter])

lemma opposite (hs : Simple G) (hc : cut G A = G) (he : link x y ∈ G) :
    (x ∈ A ↔ y ∉ A) ∧ (x ∉ A ↔ y ∈ A) := by
  have he' : link x y ∈ cut G A := by rw [hc]; exact he
  have hcard := (mem_cut.mp he').2
  have hin : x ∈ A → y ∉ A := by
    intro hx hy
    rw [inter_eq_left.mpr (link_subset.mpr ⟨hx,hy⟩),hs _ he] at hcard
    omega
  have hout : x ∉ A → y ∈ A := by
    intro hx
    by_contra hy
    have hd : Disjoint (link x y) A := by
      apply disjoint_left.mpr
      intro z hz hA
      rcases mem_link.mp hz with rfl | rfl
      · exact hx hA
      · exact hy hA
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at hcard
    omega
  tauto

lemma neighbors_size (hs : Simple G) (hx : deg G x = r)
    (hb : ∀ y, link x y ∈ G → y ∈ B) :
    (univ.filter fun y : ↥B => link x y.val ∈ G).card = r := by
  let f (y : ↥B) := link x y.val
  have hi : Function.Injective f := (link_inj x).comp Subtype.val_injective
  have he : (univ.filter fun y : ↥B => link x y.val ∈ G).image f = starAt G x := by
    ext e
    constructor
    · intro he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      exact mem_star.mpr ⟨(mem_filter.mp hy).2,by simp [f]⟩
    · intro he
      obtain ⟨hg,hx⟩ := mem_star.mp he
      obtain ⟨y,_,rfl⟩ := hs.ends hg hx
      exact mem_image.mpr ⟨⟨y,hb y hg⟩,mem_filter.mpr ⟨mem_univ _,hg⟩,rfl⟩
  rw [← card_image_of_injective _ hi,he]
  exact hx

abbrev Across (G : Edges V) (U A : Finset V) (x : ↥(left U A)) (y : ↥(right U A)) :=
  link x.val y.val ∈ G

lemma row_size (hs : Simple G) (hu : Carried G U) (hc : cut G A = G)
    (hr : ∀ x ∈ U, deg G x = r) (x : ↥(left U A)) :
    (univ.filter (Across G U A x)).card = r := by
  refine neighbors_size hs (hr _ (left_mem x).1) (fun y he => ?_)
  exact mem_sdiff.mpr ⟨(link_subset.mp (hu _ he)).2,(opposite hs hc he).1.mp (left_mem x).2⟩

lemma col_size (hs : Simple G) (hu : Carried G U) (hc : cut G A = G)
    (hr : ∀ x ∈ U, deg G x = r) (y : ↥(right U A)) :
    (univ.filter fun x => Across G U A x y).card = r := by
  have he : (univ.filter fun x => Across G U A x y) =
      univ.filter (fun x : ↥(left U A) => link y.val x.val ∈ G) := by
    ext x
    rw [mem_filter,mem_filter]
    unfold Across
    rw [link_comm y.val x.val]
  rw [he]
  refine neighbors_size hs (hr _ (right_mem y).1) (fun x he => ?_)
  exact mem_inter.mpr ⟨(link_subset.mp (hu _ he)).2,(opposite hs hc he).2.mp (right_mem y).2⟩

end

end SpectralFactors.Bipartite
