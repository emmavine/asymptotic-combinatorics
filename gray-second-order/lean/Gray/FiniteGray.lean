module

public import Gray.AlternatingPairs
public import Gray.CoordinateFactors

/-!
# A finite upper bound for the number of cyclic Gray codes
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (deg deg_pos_iff deg_union_of_disjoint eq_of_deg_le_one V adj_iff_flip adj_flip)
open RuskeySavage.Win (val)
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {d : ℕ} {u v : V d} {i : Fin d} {M : Finset (Sym2 (V d))}

lemma dirs_Q (v : V d) : dirs (Q d) v = univ := by
  ext j
  rw [mem_dirs]
  exact iff_of_true (adj_flip j v) (mem_univ _)

lemma val_Q (v : V d) : val (Q d) v = d := by
  rw [← dirs_card le_rfl,dirs_Q,card_univ,Fintype.card_fin]

lemma val_delete {F : Finset (Sym2 α)} (hf : F ∈ edgeFamily G) (v : α) :
    val (G.deleteEdges F) v + deg F v = val G v := by
  have hs : F ⊆ G.edgeFinset := fun e he => mem_edgeFinset.mpr (mem_edgeFamily.mp hf e he)
  rw [val_deg,val_deg,edgeFinset_deleteEdges,← deg_union_of_disjoint disjoint_sdiff.symm,
    sdiff_union_of_subset hs]

lemma delete_regular (hm : M ∈ perfect (Q d)) (v : V d) :
    val ((Q d).deleteEdges M) v = d - 1 := by
  have h := mem_perfect.mp hm
  have hh := val_delete (mem_edgeFamily.mpr h.1.1) v
  rw [val_Q,h.2] at hh
  omega

lemma pm_delete (hd : 1 ≤ d) (hm : M ∈ perfect (Q d)) :
    PM ((Q d).deleteEdges M) ≤ PM (Q (d-1)) ^ 2 := by
  have he : d - (d-1) = 1 := by omega
  simpa only [he,pow_one] using pm_regular (deleteEdges_le (G := Q d) M) (delete_regular hm)

theorem finite_gray (d : ℕ) (hd : 1 ≤ d) :
    2 * H d ≤ PM (Q d) * PM (Q (d-1)) ^ 2 :=
  ham_le_delete (cube_colour d) (fun _ => pm_delete hd)

end Gray3.DegreeModel
