module

public import SteinerMaxima.Geometry.Alphabet

@[expose] public section

/-! Renaming the point set preserves all matching counts with no forbidden points. -/

namespace SteinerMaxima.Geometry

open Finset SteinerMatchings
open scoped BigOperators Classical

noncomputable section

variable {d n p r : ℕ} {o : Bool} {E F : System n}
  {x y : Fin n → Fin r → ZMod p}

theorem rename_le (e : Equiv.Perm (Fin n)) (he : ∀ i, y (e i) = x i) (d k : ℕ) :
    count (blocks d x) ∅ k ≤ count (blocks d y) ∅ k := by
  let f : Finset (Fin n) → Finset (Fin n) := Finset.image e
  have hi : Function.Injective f := image_injective e.injective
  apply card_le_card_of_injOn (Finset.image f) _ (image_injective hi).injOn
  intro M hm
  obtain ⟨⟨hs,hc⟩,hp⟩ := mem_matchings.mp hm
  refine mem_matchings.mpr ⟨⟨?_,by rw [card_image_of_injective _ hi,hc]⟩,
    fun _ _ => disjoint_empty_right _,?_⟩
  · intro B hB
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hB
    obtain ⟨h1,h2⟩ := block_iff.mp (hs hU)
    refine block_iff.mpr ⟨(card_image_of_injective _ e.injective).trans h1,?_⟩
    unfold f
    rw [sum_image e.injective.injOn]
    simpa only [he] using h2
  · intro B hB C hC hne
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hB
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hC
    exact (disjoint_image e.injective).mpr
      (hp.2 U hU V hV (fun heq => hne (congrArg f heq)))

theorem transport : Transport := by
  intro b m q k u hf E F hE hF
  obtain ⟨x,hx,rfl⟩ := hE
  obtain ⟨y,hy,rfl⟩ := hF
  obtain ⟨e,he⟩ := alphabet_equiv hx hy
  exact le_antisymm (rename_le e he _ _) (rename_le e.symm
    (fun j => by simpa using (he (e.symm j)).symm) _ _)

end

end SteinerMaxima.Geometry
