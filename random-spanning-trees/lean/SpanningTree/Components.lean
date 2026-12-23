module

public import Mathlib

/-!
# Finite multigraphs and the number of components

A multigraph is given by the two ends of every edge.  For a set `S` of edges, `M.conn S` is the
relation "joined by edges of `S`" and `M.cc S` is the number of its classes.
-/

@[expose] public section

open Finset
open scoped Classical

namespace SpanningTree

/-- A multigraph with vertex type `V` and edge type `E` (loops and parallel edges allowed). -/
structure MGraph (V E : Type*) where
  src : E → V
  tgt : E → V

namespace MGraph

variable {V E : Type*} [Fintype V] [Fintype E] (M : MGraph V E)

/-- `v` and `w` are joined by a path of edges of `S`. -/
def conn (S : Finset E) : Setoid V :=
  Relation.EqvGen.setoid (fun v w => ∃ e ∈ S, M.src e = v ∧ M.tgt e = w)

/-- Number of components of the graph with edge set `S`. -/
noncomputable def cc (S : Finset E) : ℕ := Nat.card (Quotient (M.conn S))

variable {M}

lemma conn_edge {S : Finset E} {e : E} (he : e ∈ S) : M.conn S (M.src e) (M.tgt e) :=
  Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩

lemma conn_le {S : Finset E} {r : Setoid V} (h : ∀ e ∈ S, r (M.src e) (M.tgt e)) :
    M.conn S ≤ r := by
  intro v w hvw
  induction hvw with
  | rel x y h' => obtain ⟨e, he, rfl, rfl⟩ := h'; exact h e he
  | refl x => exact r.refl _
  | symm x y _ ih => exact r.symm ih
  | trans x y z _ _ ih1 ih2 => exact r.trans ih1 ih2

lemma conn_mono {S T : Finset E} (h : S ⊆ T) : M.conn S ≤ M.conn T :=
  conn_le fun _ he => conn_edge (h he)

lemma conn_empty {v w : V} : M.conn ∅ v w ↔ v = w := by
  constructor
  · intro h
    exact (conn_le (M := M) (S := ∅) (r := ⊥) (by simp)) h
  · rintro rfl; exact (M.conn ∅).refl _

/-- The relation after adding one edge. -/
lemma conn_insert_iff {S : Finset E} {e : E} {v w : V} :
    M.conn (insert e S) v w ↔ M.conn S v w ∨
      (M.conn S v (M.src e) ∧ M.conn S (M.tgt e) w) ∨
      (M.conn S v (M.tgt e) ∧ M.conn S (M.src e) w) := by
  have R := fun x => (M.conn S).refl' x
  have Y := fun {x y} (h : M.conn S x y) => (M.conn S).symm' h
  have T := fun {x y z} (h : M.conn S x y) (h' : M.conn S y z) => (M.conn S).trans' h h'
  constructor
  · intro h
    induction h with
    | rel x y h' =>
      obtain ⟨f, hf, rfl, rfl⟩ := h'
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact Or.inr (Or.inl ⟨R _, R _⟩)
      · exact Or.inl (conn_edge hf)
    | refl x => exact Or.inl (R x)
    | symm x y _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Y h)
      · exact Or.inr (Or.inr ⟨Y h2, Y h1⟩)
      · exact Or.inr (Or.inl ⟨Y h2, Y h1⟩)
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with h' | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl (T h h')
      · exact Or.inr (Or.inl ⟨T h h1', h2'⟩)
      · exact Or.inr (Or.inr ⟨T h h1', h2'⟩)
      · exact Or.inr (Or.inl ⟨h1, T h2 h'⟩)
      · exact Or.inr (Or.inl ⟨h1, h2'⟩)
      · exact Or.inl (T h1 h2')
      · exact Or.inr (Or.inr ⟨h1, T h2 h'⟩)
      · exact Or.inl (T h1 h2')
      · exact Or.inr (Or.inr ⟨h1, h2'⟩)
  · have hm := conn_mono (M := M) (Finset.subset_insert e S)
    have he := conn_edge (M := M) (Finset.mem_insert_self e S)
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hm h
    · exact (M.conn _).trans' (hm h1) ((M.conn _).trans' he (hm h2))
    · exact (M.conn _).trans' (hm h1) ((M.conn _).trans' ((M.conn _).symm' he) (hm h2))

lemma conn_insert_of_conn {S : Finset E} {e : E} (h : M.conn S (M.src e) (M.tgt e)) :
    M.conn (insert e S) = M.conn S := by
  apply le_antisymm
  · exact conn_le fun f hf => by
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h
      · exact conn_edge hf
  · exact conn_mono (Finset.subset_insert e S)

lemma cc_insert_of_conn {S : Finset E} {e : E} (h : M.conn S (M.src e) (M.tgt e)) :
    M.cc (insert e S) = M.cc S := by
  unfold cc; rw [conn_insert_of_conn h]

/-- An edge joining two different components lowers their number by one. -/
lemma cc_insert_of_not_conn {S : Finset E} {e : E} (h : ¬ M.conn S (M.src e) (M.tgt e)) :
    M.cc (insert e S) + 1 = M.cc S := by
  let b : Quotient (M.conn S) := Quotient.mk _ (M.tgt e)
  let f : {q : Quotient (M.conn S) // q ≠ b} → Quotient (M.conn (insert e S)) :=
    fun q => Quotient.map' (s₁ := M.conn S) (s₂ := M.conn (insert e S)) id
      (fun _ _ h => conn_mono (Finset.subset_insert e S) h) q.1
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
      induction p using Quotient.inductionOn with | _ v
      induction q using Quotient.inductionOn with | _ w
      have h1 : M.conn (insert e S) v w := Quotient.exact hpq
      have hv : ¬ M.conn S v (M.tgt e) := fun h' => hp (Quotient.sound h')
      have hw : ¬ M.conn S w (M.tgt e) := fun h' => hq (Quotient.sound h')
      apply Subtype.ext
      apply Quotient.sound
      rcases conn_insert_iff.1 h1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h
      · exact absurd ((M.conn S).symm' h2) hw
      · exact absurd h1 hv
    · intro q
      induction q using Quotient.inductionOn with | _ v
      by_cases hv : M.conn S v (M.tgt e)
      · refine ⟨⟨Quotient.mk _ (M.src e), fun h' => h (Quotient.exact h')⟩, ?_⟩
        apply Quotient.sound
        exact conn_insert_iff.2 (Or.inr (Or.inl ⟨(M.conn S).refl' _, (M.conn S).symm' hv⟩))
      · exact ⟨⟨Quotient.mk _ v, fun h' => hv (Quotient.exact h')⟩, rfl⟩
  have h1 : M.cc (insert e S) = Nat.card {q : Quotient (M.conn S) // q ≠ b} :=
    (Nat.card_congr (Equiv.ofBijective f hf)).symm
  have h2 : 0 < Nat.card (Quotient (M.conn S)) := Nat.card_pos_iff.2 ⟨⟨b⟩, inferInstance⟩
  rw [h1]
  unfold cc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at *
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

lemma cc_insert (S : Finset E) (e : E) :
    M.cc (insert e S) + (if M.conn S (M.src e) (M.tgt e) then 0 else 1) = M.cc S := by
  split_ifs with h
  · simpa using cc_insert_of_conn h
  · exact cc_insert_of_not_conn h

lemma cc_empty : M.cc ∅ = Fintype.card V := by
  unfold cc
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective (Quotient.mk (M.conn ∅))
    ⟨fun v w h => conn_empty.1 (Quotient.exact h), Quotient.mk_surjective⟩)).symm

lemma cc_pos [Nonempty V] (S : Finset E) : 0 < M.cc S :=
  Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ (Classical.arbitrary V)⟩, inferInstance⟩

/-- Adding edges has a decreasing effect on the number of components (submodularity of the rank). -/
lemma cc_submod {A B : Finset E} (hAB : A ⊆ B) (X : Finset E) :
    M.cc B + M.cc (A ∪ X) ≤ M.cc A + M.cc (B ∪ X) := by
  induction X using Finset.induction_on with
  | empty => simp [add_comm]
  | insert e X _ ih =>
    rw [Finset.union_insert, Finset.union_insert]
    have h1 := cc_insert (M := M) (A ∪ X) e
    have h2 := cc_insert (M := M) (B ∪ X) e
    have h3 : M.conn (A ∪ X) (M.src e) (M.tgt e) → M.conn (B ∪ X) (M.src e) (M.tgt e) :=
      fun h => conn_mono (Finset.union_subset_union hAB subset_rfl) h
    split_ifs at h1 h2 <;> first | omega | tauto

lemma cc_anti {A B : Finset E} (hAB : A ⊆ B) : M.cc B ≤ M.cc A := by
  have := cc_submod (M := M) (Finset.empty_subset A) B
  have h2 : ∀ X : Finset E, M.cc X ≤ M.cc (∅ : Finset E) := by
    intro X
    induction X using Finset.induction_on with
    | empty => rfl
    | insert e X _ ih => have := cc_insert (M := M) X e; omega
  have key : ∀ X : Finset E, M.cc (A ∪ X) ≤ M.cc A := by
    intro X
    induction X using Finset.induction_on with
    | empty => simp
    | insert e X _ ih =>
      rw [Finset.union_insert]; have := cc_insert (M := M) (A ∪ X) e; omega
  simpa [Finset.union_eq_right.2 hAB] using key B

lemma cc_le_union_add (A X : Finset E) : M.cc A ≤ M.cc (A ∪ X) + X.card := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert e X he ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem he]
    have := cc_insert (M := M) (A ∪ X) e
    split_ifs at this <;> omega

lemma cc_le_card (S : Finset E) : M.cc S ≤ Fintype.card V := by
  rw [← cc_empty (M := M)]; exact cc_anti (Finset.empty_subset _)

end MGraph
end SpanningTree
