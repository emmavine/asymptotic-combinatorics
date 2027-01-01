module

public import SpectralFactors.Double.Statement

@[expose] public section

/-! The fibres of the projection of the double cover. -/

namespace SpectralFactors.Double

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {G H : Edges V} {U S e : Finset V} {E : Finset (V × Bool)}
  {x y : V} {p : V × Bool}

@[simp] lemma mem_tube : p ∈ tube U ↔ p.1 ∈ U := by simp [tube]

@[simp] lemma tube_card (U : Finset V) : (tube U).card = 2*U.card := by
  rw [tube, card_product, card_univ,Fintype.card_bool,mul_comm]

@[simp] lemma tube_univ [Fintype V] : tube (univ : Finset V) = univ := by ext; simp

lemma tube_mono (h : S ⊆ U) : tube S ⊆ tube U :=
  fun _ hp => mem_tube.mpr (h (mem_tube.mp hp))

@[simp] lemma mem_arc : p ∈ arc x y ↔ p = (x,false) ∨ p = (y,true) := mem_link

@[simp] lemma project_arc (x y : V) : project (arc x y) = link x y := by
  simp [project,arc,link]

lemma arc_ne (h : x ≠ y) : arc x y ≠ arc y x := by
  intro he
  have hx : (x,false) ∈ arc y x := he ▸ (show (x,false) ∈ arc x y by simp)
  simp [h] at hx

lemma sheet_link (h : x ≠ y) : sheet (link x y) = {arc x y,arc y x} := by
  ext E
  simp only [sheet,mem_biUnion,mem_link,mem_image,mem_erase,mem_insert,mem_singleton]
  constructor
  · rintro ⟨a,ha,b,⟨hne,hb⟩,rfl⟩
    grind
  rintro (rfl | rfl)
  · exact ⟨x,Or.inl rfl,y,⟨h.symm,Or.inr rfl⟩,rfl⟩
  exact ⟨y,Or.inr rfl,x,⟨h,Or.inl rfl⟩,rfl⟩

lemma project_sheet (he : e.card = 2) (h : E ∈ sheet e) : project E = e := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
  change E ∈ sheet (link a b) at h
  rw [sheet_link hab,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl
  · exact project_arc a b
  exact (project_arc b a).trans (link_comm _ _)

lemma sheet_card (he : e.card = 2) : (sheet e).card = 2 := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
  change (sheet (link a b)).card = 2
  rw [sheet_link hab]
  exact card_pair (arc_ne hab)

lemma project_mem (hs : Simple G) (h : E ∈ copies G) : project E ∈ G := by
  obtain ⟨e,he,hE⟩ := mem_biUnion.mp h
  rwa [project_sheet (hs _ he) hE]

lemma sheet_project (hs : Simple G) (h : E ∈ copies G) : E ∈ sheet (project E) := by
  obtain ⟨e,he,hE⟩ := mem_biUnion.mp h
  rwa [project_sheet (hs _ he) hE]

lemma mem_copies (hs : Simple G) :
    E ∈ copies G ↔ ∃ x y, link x y ∈ G ∧ E = arc x y := by
  constructor
  · intro h
    obtain ⟨e,he,hE⟩ := mem_biUnion.mp h
    obtain ⟨a,b,hab,rfl⟩ := hs.pair he
    rw [sheet_link hab,mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl
    · exact ⟨a,b,he,rfl⟩
    exact ⟨b,a,by rwa [link_comm],rfl⟩
  rintro ⟨a,b,he,rfl⟩
  have hab : a ≠ b := by
    rintro rfl
    have := hs _ he
    simp [link] at this
  exact mem_biUnion.mpr ⟨_,he,by rw [sheet_link hab]; simp⟩

lemma link_card (h : x ≠ y) : (link x y).card = 2 := card_pair h

lemma simple (hs : Simple G) : Simple (copies G) := by
  intro E h
  obtain ⟨a,b,_,rfl⟩ := (mem_copies hs).mp h
  exact link_card (by simp)

lemma carried (hs : Simple G) (hu : Carried G U) : Carried (copies G) (tube U) := by
  intro E h
  obtain ⟨a,b,he,rfl⟩ := (mem_copies hs).mp h
  obtain ⟨ha,hb⟩ := link_subset.mp (hu _ he)
  exact link_subset.mpr ⟨mem_tube.mpr ha,mem_tube.mpr hb⟩

lemma copies_mono (h : H ⊆ G) : copies H ⊆ copies G := by
  intro E he
  obtain ⟨e,he,hE⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨e,h he,hE⟩

lemma copies_filter (hs : Simple G) (p : Finset V → Prop) [DecidablePred p] :
    copies (G.filter p) = (copies G).filter (fun E => p (project E)) := by
  ext E
  constructor
  · intro h
    exact mem_filter.mpr ⟨copies_mono (filter_subset _ _) h,
      (mem_filter.mp (project_mem (hs.sub (filter_subset _ _)) h)).2⟩
  intro h
  obtain ⟨hE,hp⟩ := mem_filter.mp h
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨project_mem hs hE,hp⟩,sheet_project hs hE⟩

lemma copies_induced (hs : Simple G) (U : Finset V) :
    copies (induced G U) = induced (copies G) (tube U) := by
  unfold induced
  rw [copies_filter hs]
  ext E
  simp only [mem_filter]
  apply and_congr_right
  intro hE
  obtain ⟨a,b,_,rfl⟩ := (mem_copies hs).mp hE
  rw [project_arc,arc,link_subset,link_subset,mem_tube,mem_tube]
end

end SpectralFactors.Double
