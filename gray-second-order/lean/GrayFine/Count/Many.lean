module

public import GrayFine.Count.Colour

/-!
# The number of proper colourings

A component of a graph of maximum degree two contains at most two vertices of degree one, and the colours can be
exchanged in each component separately.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

namespace GrayFine
namespace Colour

variable {α : Type*} [Fintype α] {X : SimpleGraph α}

def leaf (X : SimpleGraph α) (x : α) : Prop := (univ.filter fun y => X.Adj x y).card = 1

lemma two_leaves (h2 : MaxTwo X) (c : X.ConnectedComponent) :
    (univ.filter fun x => leaf X x ∧ X.connectedComponentMk x = c).card ≤ 2 := by
  set H := c.toSimpleGraph with hH
  have hcon : H.Connected := c.connected_toSimpleGraph
  have hdeg : ∀ x : c, H.degree x = (univ.filter fun y => X.Adj x.1 y).card := by
    intro x
    rw [← card_neighborFinset_eq_degree]
    refine card_bij (fun y _ => y.1) (fun y hy => ?_) (fun y _ y' _ h => Subtype.ext h) fun y hy => ?_
    · rw [mem_neighborFinset] at hy
      exact mem_filter.mpr ⟨mem_univ _, hy⟩
    · have h : X.Adj x.1 y := (mem_filter.mp hy).2
      have hy' : y ∈ c.supp := c.mem_supp_of_adj_mem_supp x.2 h
      exact ⟨⟨y, hy'⟩, (mem_neighborFinset _ _ _).mpr h, rfl⟩
  have hE := hcon.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hE
  have hS := H.sum_degrees_eq_twice_card_edges
  set L : Finset c := univ.filter fun x => leaf X x.1 with hL
  have hsum : ∑ x : c, H.degree x + L.card ≤ 2 * Fintype.card c := by
    rw [hL, card_filter, ← sum_add_distrib, mul_comm, ← card_univ, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ => ?_
    rw [hdeg]
    by_cases h : leaf X x.1
    · rw [if_pos h]
      have : (univ.filter fun y => X.Adj x.1 y).card = 1 := h
      omega
    · rw [if_neg h, add_zero]
      exact h2 _
  have hL2 : L.card ≤ 2 := by omega
  refine le_trans ?_ hL2
  refine card_le_card_of_surjOn (fun x : c => x.1) fun x hx => ?_
  rw [mem_coe, mem_filter] at hx
  have hx' : x ∈ c.supp := hx.2.2
  exact ⟨⟨x, hx'⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hx.2.1⟩), rfl⟩

/-- **Many colourings.** -/
theorem many_proper (c : α → Bool) (hc : ∀ x y, X.Adj x y → c x ≠ c y) (h2 : MaxTwo X) (W : Finset α)
    (hW : ∀ x ∈ W, leaf X x) :
    ∃ k : ℕ, W.card ≤ 2 * k ∧ ∀ P : Finset (SimpleGraph α), (∀ M, Proper X M → M ∈ P) → 2 ^ k ≤ P.card := by
  obtain ⟨M, hM⟩ := exists_proper c X hc h2
  set K : Finset X.ConnectedComponent := W.image X.connectedComponentMk with hK
  refine ⟨K.card, ?_, fun P hP => ?_⟩
  · refine card_le_mul_card_image W 2 fun d _ => ?_
    refine le_trans (card_le_card fun x hx => ?_) (two_leaves h2 d)
    rw [mem_filter] at hx
    exact mem_filter.mpr ⟨mem_univ _, hW x hx.1, hx.2⟩
  have hcl : ∀ T : Finset X.ConnectedComponent, ∀ x y, X.Adj x y →
      (x ∈ {z | X.connectedComponentMk z ∈ T} ↔ y ∈ {z | X.connectedComponentMk z ∈ T}) := by
    intro T x y h
    simp only [Set.mem_setOf_eq, ConnectedComponent.connectedComponentMk_eq_of_adj h]
  set F : Finset X.ConnectedComponent → SimpleGraph α :=
    fun T => swap X M {z | X.connectedComponentMk z ∈ T} (hcl T) with hF
  have key : ∀ T ⊆ K, ∀ T' ⊆ K, F T = F T' → ∀ d ∈ T, d ∈ T' := by
    intro T hT T' _ h d hd
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (hT hd)
    obtain ⟨y, hy⟩ := card_eq_one.mp (hW w hw)
    have hwy : X.Adj w y := by
      have : y ∈ univ.filter fun z => X.Adj w z := by
        rw [hy]
        exact mem_singleton_self _
      exact (mem_filter.mp this).2
    by_contra hd'
    have a : (F T).Adj w y ↔ ¬ M.Adj w y := by
      show X.Adj w y ∧ _ ↔ _
      rw [if_pos (show w ∈ {z | X.connectedComponentMk z ∈ T} from hd)]
      exact and_iff_right hwy
    have b : (F T').Adj w y ↔ M.Adj w y := by
      show X.Adj w y ∧ _ ↔ _
      rw [if_neg (show w ∉ {z | X.connectedComponentMk z ∈ T'} from hd')]
      exact and_iff_right hwy
    rw [h, b] at a
    exact iff_not_self a
  rw [← card_powerset]
  refine card_le_card_of_injOn F (fun T _ => ?_) fun T hT T' hT' h => ?_
  · exact hP _ (proper_swap hM _ _)
  · rw [mem_coe, mem_powerset] at hT hT'
    exact Subset.antisymm (key T hT T' hT' h) (key T' hT' T hT h.symm)

end Colour
end GrayFine
