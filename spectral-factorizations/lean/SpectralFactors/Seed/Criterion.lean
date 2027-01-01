module

public import SpectralFactors.Seed.Cost

@[expose] public section

/-! The sparse family of tests rules out every small boundary. -/

namespace SpectralFactors

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Seed

variable {V : Type} {G H : Edges V} {U S T e : Finset V} {x y : V}
variable [Fintype V] {A K P : Finset V} {m : V → ℝ} {k h : ℝ}

/-- Degrees and a test for every connected seed suffice. -/
theorem criterion (hg : Simple G) (ha : A ⊆ U) (hh : 0 < h) (hk : 0 < k)
    (hm : ∀ x ∈ U, 64*h ≤ m x) (hc : Cover G U m k)
    (hd : DegreeControl G U A m)
    (hp : ∀ P ⊆ U, Joined (Trees.ball G 3) P → Pass G U A m k h P) :
    Expands (induced G A) A h := by
  by_contra hf
  obtain ⟨S,hs,hsize,hfail,hj,hi⟩ :=
    Trees.witness (hg.induced A) (induced_carried G A) hf
  have hb := internal hg ha hm hd hs hi hh
  obtain ⟨P,hps,hr,hcost,hcross⟩ := cheap hg ha hs hc hk hh hb hfail
  let K := region G U m k P
  let T := (K ∩ A) \ S
  have hsub : S ⊆ K ∩ A := subset_inter hr hs
  have hdom : Joined (Trees.ball G 3) P := by
    refine Trees.dominate (hj.mono (nbr_mono (induced_sub _ _))) hps ?_
    intro x hx
    obtain ⟨y,hy,hy'⟩ := has_nbr (hr hx) (by linarith only [hm x (ha (hs hx)),hh])
    exact ⟨y,hy,Trees.neighbor hy'⟩
  have ht := hp P ((hps.trans hs).trans ha) hdom
  change 32 * h * (side U K ∩ A).card ≤ (cut (induced G A) (K ∩ A)).card +
    2*h*k*P.card at ht
  have hl : (S.card : ℝ) ≤ (side U K ∩ A).card + (T.card : ℝ) := by
    exact_mod_cast side_lower ha hsub hsize
  have hu : ((cut (induced G A) (K ∩ A)).card : ℝ) ≤
      (cut (induced G A) S).card + ∑ x ∈ T, (deg (induced G A) x : ℝ) := by
    exact_mod_cast cut_growth (hg.induced A) hsub
  obtain ⟨hz,hw⟩ := new_vertices (T:=T) hk hm hd hcross hg rfl
  have hn : 0 ≤ h * S.card := by positivity
  linarith only [ht,hz,hw,hn,hu,hfail,hcost,mul_le_mul_of_nonneg_left hl hh.le]

end Seed

end

end SpectralFactors
