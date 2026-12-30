module

public import PositivePermanents.Effect.Uniform

@[expose] public section

/-! The worst error on the scale of the maximum. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Mixture Noise Filter Real
open scoped Topology

namespace Effect

variable {d n : ℕ} {w W : Weights d n} {δ ρ C ε : ℝ}

theorem Ready.excess_upper (h : Ready d n ε) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hw : IsMaximizer w) :
    worst d n δ ≤ (1-δ)^n * (normalized w n + 1) + ε := by
  obtain ⟨hq,_⟩ := endpoint hδ hδ' n
  apply csSup_le (errors_nonempty d h.order hδ')
  rintro _ ⟨W,hW,rfl⟩
  obtain ⟨v,hv,he⟩ := h.reduction hδ hδ' hW
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  have ha := mul_le_mul_of_nonneg_left (upper h.positive h.order hw hv) hq
  have hb := mul_le_mul_of_nonneg_left (h.center hW.1).2 hq
  have hc := mul_nonneg hq (nonnegative hw.1)
  have he' := mul_nonneg hq (nonnegative hv)
  have hm := mul_nonneg hq (by linarith [(h.center hW.1).1] : 0 ≤ multiplier W)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Ready.excess_lower (h : Ready d n ε) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hw : IsMaximizer w) :
    (1-δ)^n * (normalized w n - 1) - ε ≤ worst d n δ := by
  have hw' := mix_admissible h.order hw.1 hδ hδ'
  have hu := le_csSup (errors_bdd h.positive h.order δ hw) ⟨_,hw',rfl⟩
  have hc := mul_le_mul_of_nonneg_left (h.center hw'.1).2 (endpoint hδ hδ' n).1
  have hp := (abs_le.mp (h.profile w hw.1 _ (sub_nonneg.mpr hδ') (sub_le_self _ hδ))).1
  refine le_trans ?_ ((le_abs_self _).trans hu)
  linarith

theorem Ready.total (h : Ready d n ε) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    |worst d n δ - target d n * (n * (1-δ)^n)| ≤ ε * (1 + 2 * (n * (1-δ)^n)) := by
  obtain ⟨w,hw,hv⟩ := h.high
  have hu := h.excess_upper hδ hδ' hw
  have hl := h.excess_lower hδ hδ' hw
  rw [top_normalized _ h.positive h.order] at hu hl
  have hq := (endpoint hδ hδ' n).1
  have hn := h.order
  have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀
    (by positivity : 0 < (n:ℝ))).mp h.small) hq
  have hh : 0 ≤ n*(1-δ)^n := mul_nonneg (Nat.cast_nonneg _) hq
  obtain ⟨ha,hb⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_right ha hh,hl,hs],
    by linarith only [mul_le_mul_of_nonneg_right hb hh,hu,hs]⟩

end Effect

end

end PositivePermanents
