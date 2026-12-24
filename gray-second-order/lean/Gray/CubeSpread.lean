module

public import Gray.Punctured
public import Gray.Boundary
public import Gray.FiniteGray
public import Gray.CoordinateFactors
public import RS.GridPaths

/-!
# Local reflection bound for the cube with prescribed uncovered vertices
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (deg deg_pos_iff uncovered V)
open RuskeySavage.Win (val)
open scoped Classical

noncomputable section

namespace Gray3.DegreeModel

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {d : ℕ} {S : Finset (V d)}

lemma empty_factor (G : SimpleGraph α) : factors G (fun _ => 0) = {∅} := by
  ext E
  rw [factors,mem_filter,mem_edgeFamily,mem_singleton]
  constructor
  · rintro ⟨_,he⟩
    apply eq_empty_of_forall_notMem
    intro e hh
    have := deg_pos_iff.mpr ⟨_,hh,Sym2.out_fst_mem e⟩
    rw [he] at this
    exact this.false
  · rintro rfl
    simp [deg]

lemma mass_zero (G : SimpleGraph α) : mass G (fun _ => fixDegree 0) = 1 := by
  have hh := mass_factors G (fun _ => 0)
  rw [empty_factor,card_singleton,Nat.cast_one] at hh
  exact hh

lemma mass_target {β : Type} [DecidableEq β] (G : SimpleGraph α) (S : Finset β) (v : β) :
    mass G (fun _ => fixDegree (target S v)) = if v ∈ S then (PM G : ℝ) else 1 := by
  unfold target
  split
  · exact mass_perfect _
  · exact mass_zero _

def freeEnergy (d : ℕ) := ((2:ℝ)^d)⁻¹ * Real.log (PM (Q d))

lemma val_restrict_pos {S : Finset α} (hp : 0 < (covering G S).card) {v : α} (hv : v ∈ S) :
    0 < val (restrictTo G S) v := by
  rw [covering_restrict] at hp
  obtain ⟨M,hm⟩ := card_pos.mp hp
  obtain ⟨he,h⟩ := mem_covering.mp hm
  have hs : M ⊆ (restrictTo G S).edgeFinset := fun e hh => mem_edgeFinset.mpr (he _ hh)
  rw [val_deg]
  exact (show 0 < deg M v by simp [h,target,hv]).trans_le (RuskeySavage.deg_le_of_subset hs v)

end Gray3.DegreeModel
