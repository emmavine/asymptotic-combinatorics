module

public import BlockLaws.Comparison.Lattice.Intrinsic.Family

@[expose] public section

namespace BlockLaws.Comparison.Lattice.Intrinsic

noncomputable section

variable {D Λ m K M : ℕ} {U W : Frame D}

theorem finite_classes (U W : Frame D) (hw : 0 < W.map.range.index) :
    ∃ K : ℕ, Nonempty (Representatives U W K (W.map.range.comap U.map).index) := by
  let H := W.map.range.comap U.map
  have : W.map.range.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr hw.ne'
  have hh : H.FiniteIndex := by unfold H; infer_instance
  let m := H.index
  let Q := Mark D ⧸ H
  let _ : Fintype Q := Fintype.ofFinite _
  have hm : 0 < m := AddSubgroup.index_pos
  have hc : Fintype.card Q = m := Nat.card_eq_fintype_card.symm
  let e : Fin m ≃ Q := (Fintype.equivFinOfCardEq hc).symm
  let rep := fun r => Quotient.out (e r)
  have he (r : Fin m) : (rep r : Mark D ⧸ H) = e r := Quotient.out_eq _
  have spec (x : Mark D) (r : Fin m) :
      (∃ y, U.map (x-rep r) = W.map y) ↔ (x : Mark D ⧸ H) = e r := by
    rw [← he,QuotientAddGroup.eq_iff_sub_mem]
    change (∃ y, U.map (x-rep r) = W.map y) ↔ ∃ y, W.map y = U.map (x-rep r)
    exact exists_congr fun _ => eq_comm
  let f := fun p : Fin m × Fin D => (rep p.1 p.2).natAbs
  obtain ⟨K,hK⟩ := (Set.finite_range f).bddAbove
  refine ⟨max m K,⟨⟨hm,le_max_left _ _,rep,?_,?_⟩⟩⟩
  · intro r d
    have h : (rep r d).natAbs ≤ max m K :=
      (hK (show f (r,d) ∈ Set.range f from ⟨_,rfl⟩)).trans (le_max_right _ _)
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    rwa [Nat.cast_natAbs,Int.cast_abs] at h'
  · intro x
    refine ⟨e.symm x,(spec _ _).mpr (e.apply_symm_apply _).symm,?_⟩
    intro r hr
    apply e.injective
    rw [e.apply_symm_apply]
    exact ((spec x r).mp hr).symm

def rel (F G : Family D Λ) := G.group.toAddSubgroup.relIndex F.group.toAddSubgroup

theorem classes_for (F G : Family D Λ) :
    ∃ K : ℕ, Nonempty (Representatives F.frame G.frame K (rel F G)) := by
  have hg : 0 < G.frame.map.range.index := by
    rw [G.realizes.range]
    exact finite_index G.rank
  have h := finite_classes F.frame G.frame hg
  rw [AddSubgroup.index_comap,G.realizes.range,F.realizes.range] at h
  exact h

theorem widen_classes (h : Nonempty (Representatives U W K m)) (hk : K ≤ M) :
    Nonempty (Representatives U W M m) := by
  obtain ⟨r⟩ := h
  exact ⟨⟨r.pos,r.size.trans hk,r.rep,fun i d => (r.bound i d).trans (Nat.cast_le.mpr hk),
    r.classes⟩⟩

/-- A common coordinate and cardinality bound, valid for both orders of each pair. -/
theorem uniform_classes (D Λ : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ F G : Family D Λ, Nonempty (Representatives F.frame G.frame M (rel F G)) := by
  choose K hK using fun p : Family D Λ × Family D Λ => classes_for p.1 p.2
  obtain ⟨M,hM⟩ := (Set.finite_range K).bddAbove
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro F G
  exact widen_classes (hK (F,G))
    ((hM (show K (F,G) ∈ Set.range K from ⟨_,rfl⟩)).trans (le_max_right _ _))

end
end BlockLaws.Comparison.Lattice.Intrinsic
