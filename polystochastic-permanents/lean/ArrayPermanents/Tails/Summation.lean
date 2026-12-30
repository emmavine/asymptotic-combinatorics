module

public import ArrayPermanents.Tails.Full

@[expose] public section

/-! Geometric summation at full and partial sizes. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings Real Bundles Multi Layers Profiles Charges
open SteinerMatchings.Budget (damp)

namespace Tails

variable {d n k j l N r p : ℕ} {w : Weights d n} {u : Bundle d n}
    {β H τ C α t η δ : ℝ}

variable {a : ℝ}

theorem geometric (k : ℕ) {S : Finset ℕ} (hs : S ⊆ range k)
    (hc : 0 ≤ C) (f : ℕ → ℂ) (h : ∀ j ∈ S, ‖f j‖ ≤ C*(1/2)^j) :
    ‖∑ j ∈ S, f j‖ ≤ C*2 := by
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  have hh := geom_sum_mul (1/2:ℝ) k
  linarith only [hh,show (0:ℝ) ≤ (1/2:ℝ)^k by positivity]

theorem Setting.short (b : Setting d H a t) (hα : 0 < α) (ha : α ≤ a)
    (h : Data w u) (ht : loss w u ≤ t) (hk : k < n)
    (hr : r ≤ 2*d) (hp : r ≤ d*(n-k)) :
    ‖sector w k ⌊α*n⌋₊ u‖ ≤ (cost d r * 2) / √((n:ℝ)^r) := by
  have hn := h.frame.size
  have hd := b.dim
  have hc := Tails.cost_pos hd r
  have hx : 0 < d*(n-k) := Nat.mul_pos (by omega) (by omega)
  rw [sector_sum h hk.le,mul_div_right_comm]
  apply geometric (k+1) Subset.rfl (by positivity)
  intro j _
  by_cases hj : j+d*(n-k) ≤ d * ⌊α*n⌋₊
  · have hj' : 0 < j+d*(n-k) := by omega
    obtain ⟨g,hg⟩ := b.valid hα ha h ht hj' hj
    have hc' := one_le_cost d
    have hh := b.gain
    have hb := g.moment.pos
    refine (estimate g hk.le _).trans ?_
    refine (mul_le_of_le_one_right (by positivity) (Budget.damp_le _ _ (loss_nonneg h))).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact partial_price hd hn hj' hr hp b.gain rfl b.discount hg
  · rw [order_zero h (lt_of_not_ge hj),norm_zero]
    positivity

theorem Setting.long (b : Setting d H a t) (hα : 0 < α) (ha : α ≤ a) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ w : Weights d n, ∀ u : Bundle d n, Data w u →
    loss w u ≤ t → ‖sector w n ⌊α*n⌋₊ u - weight w (lift u)‖ ≤ δ := by
  obtain ⟨M,hM⟩ := b.full hα ha (δ := min (δ/2) 1) (by positivity) (min_le_right _ _)
  refine ⟨M,?_⟩
  intro n hn w u h ht
  rw [sector_sum h le_rfl,← Profiles.weight_eq h,
    ← add_sum_erase _ _ (mem_range.mpr (Nat.zero_lt_succ n)),add_sub_cancel_left]
  refine (geometric (n+1) (erase_subset _ _) (C := min (δ/2) 1) (by positivity) _
    (fun j hj => hM n hn w u h ht j (Nat.pos_of_ne_zero (mem_erase.mp hj).1))).trans ?_
  linarith [min_le_left (δ/2) 1]

end Tails

end

end ArrayPermanents
