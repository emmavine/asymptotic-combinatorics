module

public import Gray.Boundary
public import Mathlib
public import RS.Cor12Aux

/-!
# Edges of the cube discovered by a walk
-/

@[expose] public section

open Finset SimpleGraph
open RuskeySavage (V hammingDist_flip_of_ne flip_apply_self flip_flip adj_flip)
open RuskeySavage renaming flip → bitFlip
open Gray3.DegreeModel
open scoped Classical

noncomputable section

namespace Gray3.WalkCost

variable {d : ℕ} {S : Finset (V d)} {x y : V d}

section Edges

variable {α : Type} [Fintype α] [DecidableEq α]

def contacts (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) (x : α) := (S.filter (G.Adj x)).card
def edges (G : SimpleGraph α) (S : Finset α) := (restrictTo G S).edgeFinset.card

lemma double_edges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    2 * edges G S = ∑ x ∈ S, contacts G S x := by
  have hh (x : α) : RuskeySavage.Win.neighbors (restrictTo G S) x =
      if x ∈ S then S.filter (G.Adj x) else ∅ := by
    ext y
    rw [RuskeySavage.Win.mem_neighbors]
    change G.Adj x y ∧ x ∈ S ∧ y ∈ S ↔ _
    by_cases h : x ∈ S <;> simp [h,and_comm]
  unfold edges
  rw [← RuskeySavage.WP3.sum_deg (fun _ he => (restrictTo G S).not_isDiag_of_mem_edgeSet
    (mem_edgeFinset.mp he))]
  simp_rw [← val_deg]
  simp only [RuskeySavage.Win.val,hh,apply_ite Finset.card,card_empty]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rfl

lemma edges_insert (G : SimpleGraph α) [DecidableRel G.Adj] {S : Finset α} {x : α} (hx : x ∉ S) :
    edges G (insert x S) = edges G S + contacts G S x := by
  have hh (v : α) : contacts G (insert x S) v =
      (if G.Adj x v then 1 else 0) + contacts G S v := by
    unfold contacts
    rw [filter_insert]
    by_cases h : G.Adj v x
    · rw [ite_eq_left h,ite_eq_left h.symm,card_insert_of_notMem (fun hh => hx (mem_filter.mp hh).1),add_comm]
    · rw [ite_eq_right h,ite_eq_right (mt SimpleGraph.Adj.symm h),zero_add]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [double_edges,sum_insert hx,hh]
  simp_rw [hh]
  rw [sum_add_distrib,sum_boole,Nat.cast_id,mul_add, double_edges]
  simp only [G.irrefl,ite_false,zero_add,contacts]
  ring

end Edges

lemma contact_bound (S : Finset (V d)) (x : V d) : contacts (Q d) S x ≤ d := by
  refine le_trans ?_ (Q_degree d x).le
  exact card_le_card (filter_subset_filter ((Q d).Adj x) (subset_univ S))

lemma contact_flip (h : x ≠ y) (i : Fin d) :
    (Q d).Adj (bitFlip i x) y ↔ hammingDist x y = 2 ∧ x i ≠ y i := by
  change hammingDist (bitFlip i x) y = 1 ↔ _
  have hn := mt hammingDist_eq_zero.mp h
  by_cases hv : x i = y i
  · have hh : bitFlip i x i ≠ y i := by simp [flip_apply_self,hv]
    have := hammingDist_flip_of_ne hh
    rw [RuskeySavage.flip_flip] at this
    simp [hv]
    omega
  · have := hammingDist_flip_of_ne hv
    simp [hv]
    omega

lemma count_flip (h : x ≠ y) :
    (∑ i : Fin d, if (Q d).Adj (bitFlip i x) y then 1 else 0 : ℕ) =
      if hammingDist x y = 2 then 2 else 0 := by
  simp_rw [contact_flip h]
  by_cases hh : hammingDist x y = 2
  · simp only [hh,true_and,ite_true,sum_boole,Nat.cast_id]
    exact hh
  · simp [hh]

end Gray3.WalkCost
