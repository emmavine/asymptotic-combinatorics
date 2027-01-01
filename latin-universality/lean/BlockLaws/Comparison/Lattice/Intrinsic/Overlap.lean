module

public import BlockLaws.Comparison.Lattice.Intrinsic.Uniform
public import BlockLaws.Comparison.Lattice.Intrinsic.Cosets

@[expose] public section

namespace BlockLaws.Comparison.Lattice.Intrinsic

noncomputable section

variable {n D : ℕ} {A B : Array3 n D} {δ : ℝ}

theorem relative_intersection (A B : Array3 n D) (δ : ℝ) :
    relative A B δ = ((lattice A δ).toAddSubgroup ⊓ (lattice B δ).toAddSubgroup).relIndex
      (lattice A δ).toAddSubgroup := (AddSubgroup.inf_relIndex_left _ _).symm

theorem relative_pos (A : Array3 n D) (h : FullRank B δ) : 0 < relative A B δ := by
  have : (lattice B δ).toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_iff.mpr (finite_index h.1).ne'
  change 0 < ((lattice B δ).toAddSubgroup.comap (lattice A δ).toAddSubgroup.subtype).index
  exact AddSubgroup.index_pos

theorem relative_eq_one (h : lattice A δ = lattice B δ) : relative A B δ = 1 := by
  rw [relative,h,AddSubgroup.relIndex_self]

/-- Comparison from the unit-lattice local law, using only conditions on
    the marks of the two arrays and no supplied bases or representatives. -/
theorem intrinsic_overlap_of_local (h : LocalLaw) : IntrinsicOverlap := by
  intro D Λ hD _hΛ δ hδ
  obtain ⟨L,hL,hU⟩ := uniform_presentation D Λ
  obtain ⟨M,hM,hR⟩ := uniform_classes D Λ
  obtain ⟨C,hC,N,hN,hcmp⟩ := overlap_of_local h D hD L δ M hL hδ hM
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn i j k s t u hs ht hu A B l ha hla hga hb hlb hgb hg
  have h₀ : 0 < n := hN.trans hn
  obtain ⟨F,hF,hA⟩ := hU A l h₀ hδ ha hla hga
  obtain ⟨G,hG,hB⟩ := hU B l h₀ hδ hb hlb hgb
  obtain ⟨r⟩ := hR F G
  obtain ⟨r'⟩ := hR G F
  have hh := hcmp n hn s t u hs ht hu A B l F.frame G.frame hA hB hg r r'
  simpa only [rel,hF,hG,relative] using hh

end
end BlockLaws.Comparison.Lattice.Intrinsic
