module

public import ArrayPermanents.Tails.Summation

@[expose] public section

/-! The three noncentral estimates with the same width and height. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings Real Bundles Multi Layers Profiles Charges
open SteinerMatchings.Budget (damp)

namespace Tails

variable {d n k j l N r p : ℕ} {w : Weights d n} {u : Bundle d n}
    {β H τ C α t η δ : ℝ}

theorem off_center (hd : 4 ≤ d) : LocalBound d := by
  obtain ⟨H,a,t,b⟩ := choose_setting hd
  refine ⟨a,t,b.apos,b.tpos,?_⟩
  intro α hα ha
  let C := max (cost d d * 2) (cost d (2*d) * 2)
  have hc := Tails.cost_pos hd d
  refine ⟨C,by unfold C; positivity,?_⟩
  intro δ hδ
  obtain ⟨N,hN⟩ := b.long hα ha hδ
  refine ⟨N+1,by omega,?_⟩
  intro n hn w u h ht
  refine ⟨hN n (by omega) w u h ht,?_,?_⟩
  · intro k hk
    exact (b.short hα ha h ht hk (by omega : d ≤ 2*d)
      (Nat.le_mul_of_pos_right _ (by omega))).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro k hk
    have hh := b.short hα ha h ht (show k < n by omega) (le_refl (2*d))
      (show 2*d ≤ d*(n-k) by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left d (by omega))
    rw [show √((n:ℝ)^(2*d)) = (n:ℝ)^d by
      rw [Nat.mul_comm 2 d,pow_mul,Real.sqrt_sq (by positivity)]] at hh
    exact hh.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

end Tails

end

end ArrayPermanents
