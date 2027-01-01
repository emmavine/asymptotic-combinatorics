module

public import SpectralFactors.Bipartite.Sides
public import Decomp.Finish.Konig

@[expose] public section

/-! Pulling an admissible bijection back to the original graph. -/

namespace SpectralFactors.Bipartite

open Finset Real
open scoped Classical

noncomputable section

variable {V : Type} {G : Edges V} {U A : Finset V} {r : ℕ}

lemma exists_bijection (hs : Simple G) (hu : Carried G U) (hc : cut G A = G)
    (hp : 0 < r) (hr : ∀ x ∈ U, deg G x = r) :
    ∃ f : ↥(left U A) ≃ ↥(right U A), ∀ x, Across G U A x (f x) := by
  apply Decomp.exists_matching _ hp
  · intro x
    rw [Set.ncard_eq_toFinset_card']
    convert row_size hs hu hc hr x using 1
    congr 1
    ext y
    simp
  · intro y
    rw [Set.ncard_eq_toFinset_card']
    convert col_size hs hu hc hr y using 1
    congr 1
    ext x
    simp

def edgesOf (f : ↥(left U A) ≃ ↥(right U A)) : Edges V :=
  univ.image fun x => link x.val (f x).val

lemma edgesOf_sub {f : ↥(left U A) ≃ ↥(right U A)}
    (h : ∀ x, Across G U A x (f x)) : edgesOf f ⊆ G := by
  intro e he
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  exact h x

lemma sides_ne (x : ↥(left U A)) (y : ↥(right U A)) : x.val ≠ y.val := by
  intro he
  exact (right_mem y).2 (he ▸ (left_mem x).2)

lemma star_left (f : ↥(left U A) ≃ ↥(right U A)) (x : ↥(left U A)) :
    starAt (edgesOf f) x.val = {link x.val (f x).val} := by
  ext e
  rw [mem_star, mem_singleton]
  constructor
  · rintro ⟨he,hx⟩
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    have hz : x = z := Subtype.ext ((mem_link.mp hx).resolve_right (sides_ne x (f z)))
    rw [hz]
  · rintro rfl
    exact ⟨mem_image_of_mem _ (mem_univ x), by simp⟩

lemma star_right (f : ↥(left U A) ≃ ↥(right U A)) (y : ↥(right U A)) :
    starAt (edgesOf f) y.val = {link (f.symm y).val y.val} := by
  ext e
  rw [mem_star, mem_singleton]
  constructor
  · rintro ⟨he,hy⟩
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    have hz : y = f z := Subtype.ext ((mem_link.mp hy).resolve_left (sides_ne z y).symm)
    rw [hz,Equiv.symm_apply_apply]
  · rintro rfl
    refine ⟨mem_image.mpr ⟨f.symm y, mem_univ _, ?_⟩, by simp⟩
    rw [Equiv.apply_symm_apply]

lemma edgesOf_one (f : ↥(left U A) ≃ ↥(right U A)) :
    ∀ x ∈ U, deg (edgesOf f) x = 1 := by
  intro x hx
  rcases split_vertex A hx with h | h
  · exact (congrArg card (star_left f ⟨x,h⟩)).trans (card_singleton _)
  · exact (congrArg card (star_right f ⟨x,h⟩)).trans (card_singleton _)

lemma edgesOf_injective :
    Function.Injective (edgesOf (U := U) (A := A)) := by
  intro f g he
  apply Equiv.ext
  intro x
  have hh := star_left f x
  rw [he,star_left] at hh
  exact Subtype.ext ((link_inj x.val) (singleton_injective hh.symm))

/-- The ambient type need not be finite. Only the support of the graph is used. -/
theorem matching_on {V : Type} {G : Edges V} {U : Finset V} {r : ℕ}
    (hs : Simple G) (hu : Carried G U) (hc : ∃ A : Finset V, cut G A = G)
    (hp : 0 < r) (hr : ∀ x ∈ U, deg G x = r) :
    ∃ H ⊆ G, ∀ x ∈ U, deg H x = 1 := by
  obtain ⟨A,hc⟩ := hc
  obtain ⟨f,hf⟩ := exists_bijection hs hu hc hp hr
  exact ⟨edgesOf f,edgesOf_sub hf,edgesOf_one f⟩

theorem matchingOn : MatchingOn := by
  intro V G U r hs hu hc hp hr
  exact matching_on hs hu hc hp hr

end

end SpectralFactors.Bipartite
