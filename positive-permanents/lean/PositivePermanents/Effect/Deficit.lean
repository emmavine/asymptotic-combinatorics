module

public import PositivePermanents.Effect.Total

@[expose] public section

/-! The one-sided error has a different scale. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Mixture Noise Filter Real
open scoped Topology

namespace Effect

variable {d n : ℕ} {w W : Weights d n} {δ ρ C ε : ℝ}

theorem Ready.deficit (h : Ready d n ε) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    (1-δ)^n/2 - 2*ε ≤ shortfall d n δ ∧ shortfall d n δ ≤ (1-δ)^n + ε := by
  obtain ⟨hq,hq'⟩ := endpoint hδ hδ' n
  have he := h.eps
  constructor
  · obtain ⟨w,hw,_,hl⟩ := h.low
    have hW := mix_admissible h.order hw hδ hδ'
    have hc := mul_le_mul_of_nonneg_left (h.center hW.1).1 hq
    have hx := (mul_le_mul_of_nonneg_left hl hq).trans (mul_le_of_le_one_left he.le hq')
    have hp := (abs_le.mp (h.profile w hw _ (sub_nonneg.mpr hδ') (sub_le_self _ hδ))).2
    have hu := le_csSup (deficits_bdd h.positive h.order δ) ⟨_,hW,rfl⟩
    refine le_trans ?_ ((le_max_left _ _).trans hu)
    linarith
  · apply csSup_le (deficits_nonempty d h.order hδ')
    rintro _ ⟨W,hW,rfl⟩
    obtain ⟨w,hw,hb⟩ := h.reduction hδ hδ' hW
    have ha := mul_nonneg hq (nonnegative hw)
    have hc := mul_le_mul_of_nonneg_left (h.center hW.1).2 hq
    exact max_le (by linarith [(abs_le.mp hb).1]) (add_nonneg hq he.le)

end Effect

end

end PositivePermanents
