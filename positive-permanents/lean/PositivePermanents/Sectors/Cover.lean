module

public import PositivePermanents.Sectors.Compare
public import ArrayPermanents.Capacity.Family

@[expose] public section

/-! Transfer from Euclidean directions to mean-square coordinates. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Envelope

namespace Sectors

variable {d n Q : ℕ} {w : Weights d n} {A : Finset (Point d n)} {F C t δ : ℝ}
  {z : Point d n → ℂ}

open Bundles

def constant (ε : ℝ) : ℝ := max 1089 (1/ε)

theorem one_le_constant (ε : ℝ) : 1 ≤ constant ε :=
  (show (1:ℝ) ≤ 1089 by norm_num).trans (le_max_left _ _)

theorem of_cover (hd : 3 ≤ d) (hn : 0 < n) (hw : Polystochastic w)
    {ε : ℝ} (he : 0 < ε) (hs : small ε) {B : Finset (Bundle d n)}
    (hb : Cover w ε B) (f : Bundle d n → ℂ)
    (ht : ‖(normalized w n:ℂ) - ∑ u ∈ B, f u‖ ≤ C/n)
    (hc : ‖f (origin d n) - (multiplier w:ℂ)‖ ≤ C/n)
    (hl : ∀ u ∈ B, ‖f u - (multiplier w:ℂ)*weight w (lift u)‖ ≤ δ)
    (ho : ∀ u ∈ B, u ≠ origin d n → ‖f u‖ ≤ C*rate n (1-level w (lift u))) :
    ∃ A z, Expansion w A z (constant ε) C δ := by
  have ha := hb.family hw hd hn hs (show 1089 ≤ constant ε from le_max_left _ _)
    ((div_le_iff₀ he).mp (le_max_right _ _))
  refine ⟨B.image lift,f ∘ lower,ha,?_,?_,?_,?_⟩
  · rw [sum_image (lift_inj hn).injOn]
    simpa only [Function.comp_apply,left_inv hn] using ht
  · have hh : lower (1 : Point d n) = origin d n := by
      rw [← origin_lift d hn,left_inv hn]
    rwa [Function.comp_apply,hh]
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [Function.comp_apply,left_inv hn]
    exact hl v hv
  · intro u hu hne
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [Function.comp_apply,left_inv hn]
    exact ho v hv (fun hv' => hne ((congrArg lift hv').trans (origin_lift d hn)))

end Sectors

end

end PositivePermanents
