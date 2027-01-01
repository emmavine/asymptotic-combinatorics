module

public import BlockLaws.Comparison.Lattice.Intrinsic.Determinant
public import BlockLaws.Comparison.Lattice.Intrinsic.Uniform

@[expose] public section

namespace BlockLaws.Comparison.Lattice.Intrinsic

noncomputable section

variable {n D i j k : ℕ} {U : Frame D} {G : Submodule ℤ (Mark D)}
    {A : Array3 n D} {s : Sizes i} {t : Sizes j} {u : Sizes k}

/-- Changing coordinates multiplies the physical Gaussian reference by one
    lattice index per free cell. -/
theorem Realizes.density (h : Realizes U G) (hv : 0 < (V A s t u).det)
    (l : Mark D) (x : Output D i j k) :
    (G.toAddSubgroup.index : ℝ)^(i*j*k) *
      reference (U.array A) (U.map l) s t u (U.embed x) = reference A l s t u x := by
  have hh : (G.toAddSubgroup.index : ℝ) ≠ 0 := by
    rw [← h.det]
    exact abs_ne_zero.mpr U.unit.ne_zero
  have hV := isUnit_iff_ne_zero.mpr hv.ne'
  rw [reference,reference,U.radius hV,h.sqrt_det]
  have cancel (a b c d : ℝ) (hd : d ≠ 0) : d*(a/(b*(d*c))) = a/(b*c) := by
    rw [show b*(d*c)=b*c*d by ring,← div_div,mul_div_cancel₀ _ hd]
  exact cancel _ _ _ _ (pow_ne_zero _ hh)

theorem tail_mono (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hu : Valid n u)
    (A : Array3 n D) (l : Mark D) {r R : ℝ} (hr : r ≤ R) :
    draw n s t u (fun X Y Z => R < radiusSq A l s t u (free A X Y Z)) ≤
      draw n s t u (fun X Y Z => r < radiusSq A l s t u (free A X Y Z)) := by
  rw [← tail_eq,← tail_eq]
  exact mass_mono (likelihood_law hn hs ht hu) fun _ hx hy => hx (hy.trans hr)

/-- The local theorem on full-rank lattices, with arbitrary positive tail radius. -/
theorem intrinsic_local_of_local (h : LocalLaw) : IntrinsicLocal := by
  intro D Λ hD _hΛ δ ρ hδ hρ
  obtain ⟨L,hL,hU⟩ := uniform_presentation D Λ
  obtain ⟨C,c,hC,hc,N,hN,hlocal⟩ :=
    h D hD L δ (min ρ 1) hL hδ (lt_min hρ zero_lt_one) (min_le_right _ _)
  refine ⟨C,c,hC,hc,N,hN,?_⟩
  intro n hn i j k s t u hs ht hu A l ha hl hg
  have hn' : 0 < n := hN.trans hn
  obtain ⟨F,hF,hA⟩ := hU A l hn' hδ ha hl hg
  have hreal : Realizes F.frame (lattice A δ) := hF ▸ F.realizes
  have hoff : ∀ x : Output D i j k, ¬ onLattice A δ x → point A s t u x = 0 := by
    intro x hx
    exact point_off fun h' => hx ((hreal.grid x).mp (hA.grid h'))
  obtain ⟨T,e,rfl,rfl,hb,hline,hgen⟩ := hA
  obtain ⟨hdet,hcentral,htail⟩ := hlocal n hn s t u hs ht hu T e hb hline hgen
  have hV := isUnit_iff_ne_zero.mpr hdet.ne'
  refine ⟨physical_det_pos F.frame hdet,finite_index hg.1,hoff,?_,?_⟩
  · intro x hx hr
    obtain ⟨y,rfl⟩ := (hreal.grid x).mpr hx
    rw [F.frame.radius hV] at hr
    rw [F.frame.point,density,index,hreal.density hdet]
    exact hcentral y hr
  · have hp := scale_pos hn'
    have hR : (min ρ 1 * scale n^7)^2 ≤ (ρ * scale n^7)^2 := by
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) _
    apply (tail_mono hn' hs ht hu _ _ hR).trans
    simp only [F.frame.read,F.frame.radius hV]
    exact htail

end
end BlockLaws.Comparison.Lattice.Intrinsic
