module

public import PositivePermanents.Noise.Sets
public import PositivePermanents.Mixture.Conclusion

@[expose] public section

/-! Simultaneous input estimates at arbitrary fixed tolerance. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Mixture Noise Filter Real
open scoped Topology

namespace Effect

variable {d n : ℕ} {w W : Weights d n} {δ ρ C ε : ℝ}

structure Ready (d n : ℕ) (ε : ℝ) : Prop where
  dim : 3 ≤ d
  size : 4 ≤ n
  eps : 0 < ε
  small : 1/(n:ℝ) ≤ ε
  high : ∃ w : Weights d n, IsMaximizer w ∧ |value w - target d n| ≤ ε
  low : ∃ w : Weights d n, Polystochastic w ∧ 1-2*ε ≤ density w ∧ normalized w n ≤ ε
  profile : ∀ w : Weights d n, Polystochastic w → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
    |normalized (mix w ρ) n - ρ^n*normalized w n - (1-ρ^n)*multiplier (mix w ρ)| ≤ ε

theorem Ready.order (h : Ready d n ε) : 0 < n := by have := h.size; omega
theorem Ready.positive (h : Ready d n ε) : 0 < d := by have := h.dim; omega

theorem endpoint (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (n : ℕ) :
    0 ≤ (1-δ)^n ∧ (1-δ)^n ≤ 1 :=
  ⟨pow_nonneg (sub_nonneg.mpr hδ') _,pow_le_one₀ (sub_nonneg.mpr hδ')
    (sub_le_self _ hδ)⟩

theorem Ready.reduction (h : Ready d n ε) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hW : Admissible δ W) :
    ∃ w : Weights d n, Polystochastic w ∧
      |normalized W n - (1-δ)^n * normalized w n - (1-(1-δ)^n)*multiplier W| ≤ ε := by
  obtain ⟨w,hw,rfl⟩ := recover h.positive h.order hδ' hW
  exact ⟨w,hw,h.profile _ hw _ (sub_nonneg.mpr hδ') (sub_le_self _ hδ)⟩

theorem Ready.center (h : Ready d n ε) (hw : Polystochastic w) :
    1/2 ≤ multiplier w ∧ multiplier w ≤ 1 := Extrema.multiplier_range hw h.positive h.order

theorem Ready.after (h : Ready d n ε) (hw : Polystochastic w)
    (hs : 1-2*ε ≤ density w) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    multiplier (mix w (1-δ)) ≤ base d + ε + δ := by
  have he := h.eps
  unfold base multiplier
  split
  · have hh := (mix_admissible h.order hw hδ hδ').1
    have hu := hh.density_le_one h.positive h.order
    have hx : 1-2*ε-2*δ ≤ density (mix w (1-δ)) := by
      rw [density_mix h.positive h.order hw]
      have hp : (1-δ)^2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hδ') (sub_le_self _ hδ)
      refine le_trans ?_ (le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg _)))
      have ht := mul_le_mul_of_nonneg_left (hw.density_le_one h.positive h.order)
        (sub_nonneg.mpr hp)
      nlinarith [sq_nonneg δ]
    have hb := exp_difference (by linarith [hh.density_nonneg] :
      -density (mix w (1-δ))/2 ≤ 0) (-1/2)
    rw [abs_of_nonneg (by linarith : 0 ≤ -density (mix w (1-δ))/2- -1/2)] at hb
    linarith
  linarith

end Effect

end

end PositivePermanents
