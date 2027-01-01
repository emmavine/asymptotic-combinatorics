module

public import BlockLaws.Comparison.Lattice.Finite
public import BlockLaws.Comparison.Lattice.Tail

@[expose] public section

namespace BlockLaws.Comparison.Lattice
open BlockLaws.Covariance

noncomputable section

/-- Uniform relative error for two possibly different integral lattices. -/
theorem overlap_of_local (h : LocalLaw) : LatticeOverlap := by
  intro D hD L δ M hL hδ _hM
  obtain ⟨C,c,hC,hc,N,hN,hlocal⟩ :=
    h D hD L δ (1/3) hL hδ (by norm_num) (by norm_num)
  let E := errorConstant C c
  have he : 0 < E := by unfold E errorConstant; positivity
  let K := markLoss D L δ * D * (M:ℝ)^2
  let T := max 3 (max K (max (32*E) (2*(M:ℝ)/c)))
  have ht₀ : 3 ≤ T := le_max_left _ _
  obtain ⟨N',hN'⟩ := exists_nat_gt (T^160)
  refine ⟨21*E,by positivity,max N N',le_max_of_le_left hN,?_⟩
  intro n hn i j k s t u hs ht hu A B l U W m r ha hb hg h₁ h₂
  have hn₀ := (le_max_left N N').trans hn
  have hn' : 0 < n := hN.trans hn₀
  have hscale := scale_cut (by linarith : 0 ≤ T)
    (hN'.le.trans (Nat.cast_le.mpr ((le_max_right N N').trans hn)))
  unfold T at hscale
  simp only [max_le_iff] at hscale
  obtain ⟨h₃,hK,hE,hM⟩ := hscale
  have hp := scale_pos hn'
  let e := E / scale n^21
  let τ := C * Real.exp (-(c * scale n^14))
  have hε : 1/scale n^21 ≤ e := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold E errorConstant
    linarith [show 0 ≤ 16*C/c^2 by positivity]
  have hε' : C/scale n^21 ≤ e := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold E errorConstant
    linarith [show 0 ≤ 16*C/c^2 by positivity]
  have hev : e ≤ 1/32 := error_small (scale_ge hn') hE
  have hτ' : (max m r : ℝ)^(i*j*k)*τ ≤ e := by
    apply (weighted_tail (scale_ge hn') hC hc (by positivity : 0 ≤ (max m r : ℝ))
      (by exact_mod_cast max_le h₁.size h₂.size) hM (cell_bound hn' hs ht hu)).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold E errorConstant
    linarith
  have hτ : τ ≤ e := by
    apply le_trans _ hτ'
    have hm : 1 ≤ (max m r : ℝ) := by
      exact_mod_cast (show 1 ≤ max m r from le_max_of_le_left h₁.pos)
    exact le_mul_of_one_le_left (by unfold τ; positivity) (one_le_pow₀ hm)
  have data (X : Array3 n D) (F : Frame D) (hX : Presented X l F L δ) :
      ∃ a : ℝ, Data X l F M s t u a e τ := by
    obtain ⟨Y,f,rfl,hf,hy,hl,hgen⟩ := hX
    obtain ⟨hdet,hcentral,htail⟩ := hlocal n hn₀ s t u hs ht hu Y f hy hl hgen
    rw [hf]
    refine data_of_reduced hD hn' hs ht hu hL hδ h₃ hK F hgen ⟨hdet,?_,htail⟩
    intro x hx
    obtain ⟨hx₀,hx₁⟩ := hcentral x hx
    exact ⟨hx₀,hx₁.trans (mul_le_mul_of_nonneg_right hε' (reference_nonneg _ _ _ _ _ _))⟩
  obtain ⟨a,da⟩ := data A U ha
  obtain ⟨b,db⟩ := data B W hb
  rw [mul_div_assoc]
  exact finite_overlap hn' hs ht hu da db hg h₁ h₂ h₃ hε hev hτ hτ'

end
end BlockLaws.Comparison.Lattice
