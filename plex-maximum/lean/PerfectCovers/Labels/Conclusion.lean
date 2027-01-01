module

public import PerfectCovers.Labels.Decode
public import PerfectCovers.Labels.Shift
public import PerfectCovers.Labels.Skeleton
public import PerfectCovers.Multiplicities.Estimate
public import PerfectCovers.Directions.Conclusion

@[expose] public section

/-! Uniform reconstruction from a dense set of nearly extremal directions. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry PerfectCovers.Half PerfectCovers.Rigidity

namespace Labelling

theorem finish (hsep : FineSeparation) (hp : ReadLabels) (hs : Sizes) : Reconstruction := by
  intro δ k r hd _ hr
  obtain ⟨β,hβ,hsep⟩ := hsep
  let D := defectBudget r
  let U := cost r
  have hD : 0 < D := by unfold D defectBudget; positivity
  have hU : 0 < U := by unfold U cost; positivity
  obtain ⟨J,hJ⟩ := exists_nat_ge (max U (max D (cap D δ)))
  obtain ⟨N,hN⟩ := exists_nat_ge (100*U)
  let C := max 1 J
  obtain ⟨h₁,h₂,h₃⟩ : U ≤ C ∧ D ≤ C ∧ cap D δ ≤ C := by
    simpa only [max_le_iff] using hJ.trans (Nat.cast_le.mpr (le_max_right 1 J))
  refine ⟨min (1/100) β,by positivity,C,max 1 N,le_max_left _ _,le_max_left _ _,?_⟩
  intro m hm e he he' S T hS hT J hAdd hFin p s hcat
  obtain ⟨G,hG,hF,a,q,hq,hmem,hcov,hbad,hclose⟩ := hp m (by omega) S hS k r hr T J p s hcat
  have hA := hT.reps
  obtain ⟨hex,hey⟩ := le_min_iff.mp he'
  have hu := (hsep e he hey m (by omega)).1 _ (graph_polystochastic hS)
  let W := univ.image q
  have hw : W.card = Fintype.card G := by
    rw [show W = univ.image q from rfl,card_image_of_injective _ hq,card_univ,AddChar.card_eq]
  have hw₁ : Stability.keep S T k ⊆ W := by
    intro u hu
    obtain ⟨χ,hχ⟩ := hcov u hu
    exact mem_image.mpr ⟨χ,mem_univ _,hχ⟩
  have hw₂ : W ⊆ T := by
    intro u hu
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hu
    exact hmem _
  have hlo : (1/2+δ)*m ≤ Fintype.card G := by
    rw [← hw]
    exact hT.size.trans (Nat.cast_le.mpr (card_le_card hw₁))
  have hhi : (Fintype.card G:ℝ) ≤ 2*m := by
    rw [← hw]
    exact (Nat.cast_le.mpr (card_le_card hw₂)).trans ((hu.2.1 T hA).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  have ha (χ : AddChar G ℂ) := (hA.good _ (hmem χ)).1
  have hap (χ ψ : AddChar G ℂ) (hne : χ ≠ ψ) : Apart e (q χ) (q ψ) :=
    hu.2.2.1 _ (ha χ) trivial _ (ha ψ) trivial
      (fun heq => hne (hq (hA.distinct _ (hmem χ) _ (hmem ψ) heq)))
  obtain ⟨hcard,hcount⟩ := hs δ U e hd hU he hex m (by omega)
    (hN.trans (Nat.cast_le.mpr (by omega))) S G a q hS hlo hhi (fun χ => (ha χ).1.1)
    hap hclose D hD hbad
  refine ⟨G,hG,hF,a,q,hq,hmem,hcov,?_,?_,?_,fun χ => (hclose χ).mono h₁⟩
  · have hh := hcard.trans (add_le_add_right h₃ (m:ℝ))
    exact_mod_cast hh
  · intro i
    have hh := (hcount i).trans (add_le_add_right h₃ ((support a i).card:ℝ))
    exact_mod_cast hh
  · have hh := hbad.trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg m))
    exact_mod_cast hh

end Labelling

theorem Half.reconstruction : Half.Reconstruction :=
  Labelling.sufficient Labelling.decode Labelling.shift Labelling.sizes
    (Labelling.finish fine_separation)

end

end PerfectCovers
