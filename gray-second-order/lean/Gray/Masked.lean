module

public import Gray.DegreeCounts
public import Gray.Boundary
public import Gray.CubeSpread

/-!
# Weights on induced graphs and addition of an edge
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (deg deg_pos_iff deg_eq_zero_iff)
open RuskeySavage.Win (val neighbors mem_neighbors)
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

variable {α : Type} [Fintype α] [DecidableEq α] {G H : SimpleGraph α}
  {S T : Finset α} {x y : α} {z : ℝ}

lemma restrict_support {E : Finset (Sym2 α)} (he : E ∈ edgeFamily G) :
    E ∈ edgeFamily (restrictTo G S) ↔ ∀ v ∉ S, deg E v = 0 := by
  constructor
  · intro h v hv
    apply deg_eq_zero_iff.mpr
    intro e hh hve
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact hv (((mem_edgeSet _).mp (mem_edgeFamily.mp h _ hh)).2.1)
  · intro h
    apply mem_edgeFamily.mpr
    intro e hh
    have hm (v : α) (hv : v ∈ e) : v ∈ S := by
      by_contra hn
      exact (deg_pos_iff.mpr ⟨_,hh,hv⟩).ne' (h _ hn)
    induction e using Sym2.inductionOn with
    | _ v w => exact (mem_edgeSet _).mpr ⟨(mem_edgeSet _).mp (mem_edgeFamily.mp he _ hh),
        hm _ (Sym2.mem_mk_left _ _),hm _ (Sym2.mem_mk_right _ _)⟩

end Gray3.DegreeModel
