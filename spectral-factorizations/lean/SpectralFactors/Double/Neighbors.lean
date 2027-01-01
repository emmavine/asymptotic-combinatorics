module

public import SpectralFactors.Double.Sheets

@[expose] public section

/-! The cover preserves degrees and reverses the second coordinate. -/

namespace SpectralFactors.Double

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {G : Edges V} {U S : Finset V} {x y : V} {i j : Bool}

lemma project_link (p q : V × Bool) : project (link p q) = link p.1 q.1 := by
  ext x
  simp only [project,mem_image,mem_link]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rcases hv with rfl | rfl <;> simp
  rintro (rfl | rfl)
  · exact ⟨p,Or.inl rfl,rfl⟩
  exact ⟨q,Or.inr rfl,rfl⟩

lemma link_copies (hs : Simple G) :
    link (x,i) (y,j) ∈ copies G ↔ link x y ∈ G ∧ j = !i := by
  constructor
  · intro h
    have hg := project_mem hs h
    rw [project_link] at hg
    refine ⟨hg,?_⟩
    obtain ⟨a,b,he,hab⟩ := (mem_copies hs).mp h
    have hx : (a,false) ∈ link (x,i) (y,j) := by rw [hab]; simp
    have hy : (b,true) ∈ link (x,i) (y,j) := by rw [hab]; simp
    simp only [mem_link,Prod.mk.injEq] at hx hy
    cases i <;> cases j <;> simp_all
  rintro ⟨he,rfl⟩
  cases i
  · exact (mem_copies hs).mpr ⟨x,y,he,rfl⟩
  exact (mem_copies hs).mpr ⟨y,x,by rwa [link_comm],link_comm _ _⟩

lemma embed_injective (A : Finset V) : Function.Injective (embed A) :=
  fun _ _ h => congrArg Prod.fst h

@[simp] lemma mem_transversal {A : Finset V} {p : V × Bool} :
    p ∈ transversal U A ↔ p.1 ∈ U ∧ p = embed A p.1 := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨hx,rfl⟩
  rintro ⟨h,h'⟩
  exact mem_image.mpr ⟨_,h,h'.symm⟩

@[simp] lemma card_transversal (U A : Finset V) : (transversal U A).card = U.card :=
  card_image_of_injective _ (embed_injective A)

variable [Fintype V]

lemma mem_nbr_copies (hs : Simple G) {p q : V × Bool} :
    q ∈ nbr (copies G) p ↔ q.1 ∈ nbr G p.1 ∧ q.2 = !p.2 := by
  rw [mem_nbr,mem_nbr,link_copies hs]

lemma nbr_copies (hs : Simple G) (p : V × Bool) :
    nbr (copies G) p = (nbr G p.1).image (fun y => (y,!p.2)) := by
  ext q
  rw [mem_nbr_copies hs,mem_image]
  constructor
  · rintro ⟨hq,hb⟩
    exact ⟨_,hq,Prod.ext rfl hb.symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨hx,rfl⟩

lemma degree (hs : Simple G) (p : V × Bool) : deg (copies G) p = deg G p.1 := by
  rw [← card_nbr (simple hs),nbr_copies hs,← card_nbr hs]
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

lemma restricted_neighbors (hs : Simple G) (p : V × Bool) (S : Finset V) :
    (nbr (copies G) p ∩ tube S).card = (nbr G p.1 ∩ S).card := by
  have he : nbr (copies G) p ∩ tube S =
      (nbr G p.1 ∩ S).image (fun y => (y,!p.2)) := by
    ext q
    rw [mem_inter,mem_nbr_copies hs,mem_tube,mem_image]
    constructor
    · rintro ⟨⟨hq,hb⟩,hs⟩
      exact ⟨_,mem_inter.mpr ⟨hq,hs⟩,Prod.ext rfl hb.symm⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨(mem_inter.mp hx).1,rfl⟩,(mem_inter.mp hx).2⟩
  rw [he]
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
end

end SpectralFactors.Double
