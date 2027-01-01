module

public import PlexMaximum.Copies.Reduction
public import PlexMaximum.Copies.Projection

@[expose] public section

/-! Exact matching of the two systems of representatives, and the copy formula. -/

namespace PlexMaximum.Copies

open NearTransversals PerfectCovers Finset
open scoped Classical ComplexConjugate

noncomputable section

/-- Bijection of classes with the correct complex weight, before taking real parts. -/
theorem same_mass {r : ℕ} (hr : 1 ≤ r) : SameMass r := by
  intro n hn L hL T ht hs ε he hsmall A hA B hB
  have rep (u : Point n) (hu : u ∈ A) :=
    hB.complete (inflate r u) (peak_inflate hr hn hL ht hs (hA.good u hu).1) trivial
  choose f hf heq using rep
  unfold stationarySum mass
  symm
  refine sum_bij f hf ?_ ?_ ?_
  · intro u hu v hv huv
    have hh := heq u hu
    rw [huv] at hh
    exact hA.distinct _ hu _ hv
      ((equivalent_inflate_iff hr hn u v).mp (hh.symm.trans (heq v hv)))
  · intro y hy
    obtain ⟨v,hv,hvy⟩ := classify hr hn hL ht hs he hsmall (hB.good y hy).1
    obtain ⟨u,hu,huv⟩ := hA.complete v hv trivial
    have hh := (equivalent_inflate_iff hr hn u v).mpr huv
    exact ⟨u,hu,hB.distinct _ (hf u hu) _ hy ((heq u hu).trans (hh.trans hvy))⟩
  · intro u hu
    rw [(heq u hu).form_eq T,(heq u hu).Z_eq]
    exact (weight_inflate hr hn hL ht hs (hA.good u hu).1).symm

/-- Uniform in the Latin square, the supported perturbation and the representatives. -/
theorem copy_formula {r : ℕ} (hr : 1 ≤ r) : PlexMaximum.CopyFormula r :=
  copy_formula_of_mass hr (same_mass hr)

end

end PlexMaximum.Copies
