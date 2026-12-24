module

public import Gray.Punctured

/-!
# Induced graph and boundary of a set of vertices
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (deg deg_pos_iff)
open RuskeySavage.Win (val neighbors mem_neighbors)
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α} {U : Finset α}

def restrictTo (G : SimpleGraph α) (U : Finset α) : SimpleGraph α where
  Adj v w := G.Adj v w ∧ v ∈ U ∧ w ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype α] [DecidableEq α] in
lemma restrict_sub (G : SimpleGraph α) (U : Finset α) : restrictTo G U ≤ G := fun _ _ h => h.1

lemma covering_restrict (G : SimpleGraph α) (U : Finset α) :
    covering G U = covering (restrictTo G U) U := by
  ext M
  rw [mem_covering,mem_covering]
  refine and_congr_left fun h => ⟨?_,fun hs e he => edgeSet_mono (restrict_sub _ _) (hs e he)⟩
  intro hs e he
  have hh (v : α) (hv : v ∈ e) : v ∈ U := by
    have hp := deg_pos_iff.mpr ⟨_,he,hv⟩
    by_contra hn
    simp [h,target,hn] at hp
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact (mem_edgeSet _).mpr ⟨(mem_edgeSet _).mp (hs _ he),
      hh _ (Sym2.mem_mk_left _ _),hh _ (Sym2.mem_mk_right _ _)⟩

def across (G : SimpleGraph α) (U : Finset α) : SimpleGraph α where
  Adj v w := G.Adj v w ∧ ¬ (v ∈ U ↔ w ∈ U)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun he => h.2 he.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def boundarySize (G : SimpleGraph α) (U : Finset α) := (across G U).edgeFinset.card

lemma across_in {v : α} (hv : v ∈ U) :
    val (across G U) v + val (restrictTo G U) v = val G v := by
  have hh : neighbors (across G U) v = (neighbors G v).filter (fun w => w ∉ U) := by
    ext w
    rw [mem_neighbors,mem_filter,mem_neighbors]
    change G.Adj v w ∧ ¬ (v ∈ U ↔ w ∈ U) ↔ _
    simp [hv]
  have hi : neighbors (restrictTo G U) v = (neighbors G v).filter (fun w => w ∈ U) := by
    ext w
    rw [mem_neighbors,mem_filter,mem_neighbors]
    change G.Adj v w ∧ v ∈ U ∧ w ∈ U ↔ _
    simp [hv]
  rw [RuskeySavage.Win.val,RuskeySavage.Win.val,RuskeySavage.Win.val,hh,hi,add_comm]
  exact card_filter_add_card_filter_not _

omit [Fintype α] in
lemma edge_meets_once {e : Sym2 α} (he : e ∈ (across G U).edgeSet) :
    (U.filter fun x => x ∈ e).card = 1 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hn : ¬ (x ∈ U ↔ y ∈ U) := ((mem_edgeSet _).mp he).2
    rw [card_eq_one]
    by_cases h : x ∈ U
    · have h' : y ∉ U := fun h' => hn (iff_of_true h h')
      refine ⟨x,?_⟩
      ext z
      simp only [mem_filter,Sym2.mem_iff,mem_singleton]
      grind
    · have h' : y ∈ U := by by_contra hy; exact hn (iff_of_false h hy)
      refine ⟨y,?_⟩
      ext z
      simp only [mem_filter,Sym2.mem_iff,mem_singleton]
      grind

lemma boundary_sum (G : SimpleGraph α) (U : Finset α) :
    boundarySize G U = ∑ v ∈ U, val (across G U) v := by
  simp_rw [val_deg,deg,card_filter]
  rw [sum_comm]
  symm
  trans ∑ _ ∈ (across G U).edgeFinset, (1 : ℕ)
  · apply sum_congr rfl
    intro e he
    rw [← card_filter]
    exact edge_meets_once (mem_edgeFinset.mp he)
  · simp [boundarySize]

theorem boundary_difference (G : SimpleGraph α) (U : Finset α) :
    boundarySize G U = ∑ v ∈ U, (val G v - val (restrictTo G U) v) := by
  rw [boundary_sum]
  exact sum_congr rfl fun v hv => by rw [← across_in (G := G) hv,Nat.add_sub_cancel]

theorem boundary_double (G : SimpleGraph α) (U : Finset α) :
    ∑ v, val (across G U) v = 2 * boundarySize G U := by
  simp_rw [val_deg]
  exact RuskeySavage.WP3.sum_deg (fun _ h => (across G U).not_isDiag_of_mem_edgeSet
    (mem_edgeFinset.mp h))

end Gray3.DegreeModel
