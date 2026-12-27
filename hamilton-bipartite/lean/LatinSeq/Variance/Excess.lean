module

public import LatinSeq.Steps
public import LatinSeq.Common
public import OneFactorizations.Cumulants.Graphs

@[expose] public section

/-!
# The excess of a set of edges of a pattern

`excess`: if `H` has `v + w` vertices, `h` edges and `χ` components, with `v + w + 1 ≤ h + χ`, then every `S ⊆ H`
satisfies `|S| ≤ |V(S)| + (h + χ - 1 - v - w)`.
-/

namespace LatinSeq.Moments

open Finset
open OneFactorizations.Cumulants (chiG chiG_le_add)
open scoped Classical

noncomputable section

variable {v w : ℕ}

/-- The edges as unordered pairs of vertices. -/
def sy (e : Fin v × Fin w) : Sym2 (Fin v ⊕ Fin w) := s(Sum.inl e.1, Sum.inr e.2)

lemma graph_eq (H : Pat v w) : H.graph = SimpleGraph.fromEdgeSet ((H.image sy : Finset _) : Set (Sym2 _)) := by
  ext a b
  rw [Pat.graph, SimpleGraph.fromRel_adj, SimpleGraph.fromEdgeSet_adj, and_comm]
  refine and_congr_left fun _ => ?_
  rw [mem_coe, mem_image]
  constructor
  · rintro (⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩)
    exacts [⟨e, he, rfl⟩, ⟨e, he, Sym2.eq_swap⟩]
  · rintro ⟨e, he, h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨e, he, h1.symm, h2.symm⟩, Or.inr ⟨e, he, h1.symm, h2.symm⟩]

/-- The vertices of a set of edges. -/
def vs (S : Pat v w) : Finset (Fin v ⊕ Fin w) :=
  (S.image Prod.fst).map Function.Embedding.inl ∪ (S.image Prod.snd).map Function.Embedding.inr

lemma card_vs (S : Pat v w) : (vs S).card ≤ (S.image Prod.fst).card + (S.image Prod.snd).card :=
  (card_union_le _ _).trans_eq (by rw [card_map, card_map])

lemma mem_vs {S : Pat v w} {a b : Fin v ⊕ Fin w} (h : S.graph.Adj a b) : a ∈ vs S := by
  rw [Pat.graph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
  · exact mem_union_left _ (mem_map_of_mem _ (mem_image_of_mem _ he))
  · exact mem_union_right _ (mem_map_of_mem _ (mem_image_of_mem _ he))

lemma reach_out {S : Pat v w} {a b : Fin v ⊕ Fin w} (ha : a ∉ vs S) (h : S.graph.Reachable a b) : a = b := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons h _ => exact absurd (mem_vs h) ha

/-- The isolated vertices, and one more component. -/
lemma comps_ge {S : Pat v w} (hS : S.Nonempty) : v + w + 1 ≤ comps S + (vs S).card := by
  obtain ⟨e, he⟩ := hS
  have he' : Sum.inl e.1 ∈ vs S := mem_union_left _ (mem_map_of_mem _ (mem_image_of_mem _ he))
  set f : Option {x : Fin v ⊕ Fin w // x ∉ vs S} → S.graph.ConnectedComponent := fun o =>
    S.graph.connectedComponentMk (o.elim (Sum.inl e.1) Subtype.val) with hf
  have inj : Function.Injective f := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · have q : b = Sum.inl e.1 := reach_out hb (SimpleGraph.ConnectedComponent.exact h).symm
      exact absurd he' (q ▸ hb)
    · have q : a = Sum.inl e.1 := reach_out ha (SimpleGraph.ConnectedComponent.exact h)
      exact absurd he' (q ▸ ha)
    · have := reach_out ha (SimpleGraph.ConnectedComponent.exact h)
      simp only [Option.elim] at this
      subst this; rfl
  have h1 := Nat.card_le_card_of_injective f inj
  rw [Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
  have h2 : (vs S).card ≤ v + w := (card_le_univ _).trans_eq (by simp)
  unfold comps
  omega

lemma excess {H : Pat v w} (hH : v + w + 1 ≤ H.card + comps H) {S : Pat v w} (hS : S ⊆ H) :
    S.card + (v + w + 1) ≤ (S.image Prod.fst).card + (S.image Prod.snd).card + (H.card + comps H) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hH
  have h1 := chiG_le_add ((S.image sy : Finset _) : Set (Sym2 (Fin v ⊕ Fin w))) ((H \ S).image sy)
  rw [← coe_union, ← image_union, union_sdiff_of_subset hS, ← graph_eq, ← graph_eq] at h1
  have h2 : comps S ≤ comps H + ((H \ S).image sy).card := h1
  have h3 : ((H \ S).image sy).card ≤ H.card - S.card := card_image_le.trans_eq (card_sdiff_of_subset hS)
  have h4 := card_le_card hS
  have h5 := comps_ge hne
  have h6 := card_vs S
  omega

end

end LatinSeq.Moments
