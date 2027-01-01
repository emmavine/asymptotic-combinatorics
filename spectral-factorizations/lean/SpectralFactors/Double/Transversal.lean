module

public import SpectralFactors.Double.Tube
public import SpectralFactors.Double.Neighbors

@[expose] public section

/-! A transversal lifts precisely the edges of a cut. -/

namespace SpectralFactors.Double

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {G : Edges V} {U A S e : Finset V} {x y : V}

def raised (A e : Finset V) : Finset (V × Bool) := e.image (embed A)

lemma raised_link (A : Finset V) (x y : V) :
    raised A (link x y) = link (embed A x) (embed A y) := by
  ext p
  simp only [raised,mem_image,mem_link]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases hz with rfl | rfl <;> simp
  rintro (rfl | rfl)
  · exact ⟨x,Or.inl rfl,rfl⟩
  exact ⟨y,Or.inr rfl,rfl⟩

@[simp] lemma mem_transversal_embed : embed A x ∈ transversal S A ↔ x ∈ S := by
  rw [mem_transversal]
  exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

lemma raised_cut (hs : Simple G) (he : e ∈ G) :
    raised A e ∈ copies G ↔ e ∈ cut G A := by
  obtain ⟨a,b,hab,rfl⟩ := hs.pair he
  rw [raised_link,embed,embed,link_copies hs,mem_cut,inter_link hab]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha,hb]

lemma induced_transversal (hs : Simple G) (hu : Carried G U) (A : Finset V) :
    induced (copies G) (transversal U A) = (cut G A).image (raised A) := by
  ext E
  constructor
  · intro h
    obtain ⟨h,hsub⟩ := mem_induced.mp h
    obtain ⟨x,y,hxy,rfl⟩ := (mem_copies hs).mp h
    obtain ⟨hx,hy⟩ := link_subset.mp hsub
    have hex : (x,false) = embed A x := (mem_transversal.mp hx).2
    have hey : (y,true) = embed A y := (mem_transversal.mp hy).2
    have he : raised A (link x y) = arc x y := by rw [raised_link,← hex,← hey]; rfl
    refine mem_image.mpr ⟨_,(raised_cut hs hxy).mp ?_,he⟩
    rw [he]
    exact (mem_copies hs).mpr ⟨x,y,hxy,rfl⟩
  intro h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  have he' := cut_sub _ _ he
  exact mem_induced.mpr ⟨(raised_cut hs he').mpr he,image_mono (embed A) (hu _ he')⟩

lemma toll_raised (he : e.card = 2) (S A : Finset V) :
    toll (transversal S A) (raised A e) = toll S e := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
  change toll _ (raised A (link a b)) = toll S (link a b)
  rw [raised_link,toll_link ((embed_injective A).ne hab),toll_link hab]
  simp only [mem_transversal_embed]

theorem transversalBoundary : TransversalBoundary := by
  intro V _ G U A hs hu S hS
  have h : transversal S A ⊆ transversal U A := image_mono (embed A) hS
  refine ⟨h,card_transversal _ _,?_,?_⟩
  · rw [card_transversal,card_transversal,card_sdiff_of_subset hS]
  rw [induced_transversal hs hu,← toll_total,← toll_total]
  have hi : Function.Injective (raised A) := image_injective (embed_injective A)
  rw [sum_image hi.injOn]
  exact sum_congr rfl fun e he => toll_raised (hs _ (cut_sub _ _ he)) _ _
end

end SpectralFactors.Double
