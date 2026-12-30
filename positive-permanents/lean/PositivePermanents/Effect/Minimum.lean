module

public import PositivePermanents.Effect.Deficit

@[expose] public section

/-! A lower envelope attained to vanishing absolute error. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Mixture Noise Filter Real
open scoped Topology

namespace Effect

variable {d n : ℕ} {w W : Weights d n} {δ ρ C ε : ℝ}

theorem Ready.minimum (h : Ready d n ε) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    |minimumValue d n δ - base d * (1-(1-δ)^n)| ≤ 3*ε + δ := by
  obtain ⟨hq,hq'⟩ := endpoint hδ hδ' n
  have he := h.eps
  have hq₀ := sub_nonneg.mpr hq'
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le]
    apply le_csInf (values_nonempty d h.order hδ')
    rintro _ ⟨W,hW,rfl⟩
    obtain ⟨w,hw,hb⟩ := h.reduction hδ hδ' hW
    have hc := mul_le_mul_of_nonneg_left (base_le h.positive h.order hW.1) hq₀
    linarith [(abs_le.mp hb).1,mul_nonneg hq (nonnegative hw)]
  · obtain ⟨w,hw,hs,hl⟩ := h.low
    have hW := mix_admissible h.order hw hδ hδ'
    have hc := mul_le_mul_of_nonneg_left (h.after hw hs hδ hδ') hq₀
    have hx := (mul_le_mul_of_nonneg_left hl hq).trans (mul_le_of_le_one_left he.le hq')
    have hp := (abs_le.mp (h.profile w hw _ (sub_nonneg.mpr hδ') (sub_le_self _ hδ))).2
    have hu := csInf_le (values_bdd d n δ) ⟨_,hW,rfl⟩
    unfold minimumValue
    linarith [mul_nonneg hq (add_nonneg he.le hδ)]

end Effect

end

end PositivePermanents
