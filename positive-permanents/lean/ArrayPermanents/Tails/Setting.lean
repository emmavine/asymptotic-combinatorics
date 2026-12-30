module

public import ArrayPermanents.Tails.Price

@[expose] public section

/-! A sector width and a height that work for every order simultaneously. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings Real Bundles Multi Layers Profiles Charges
open SteinerMatchings.Budget (damp)

namespace Tails

variable {d n k j l N r p : ℕ} {w : Weights d n} {u : Bundle d n}
    {β H τ C α t η δ : ℝ}

structure Setting (d : ℕ) (H a t : ℝ) : Prop where
  dim : 4 ≤ d
  gain : 1 ≤ H
  apos : 0 < a
  tpos : 0 < t
  discount : orderCost d / H * reserve d ≤ 1/2
  quarter : orderCost d / H ≤ 1/4
  small : ∀ α : ℝ, 0 < α → α ≤ a → ∀ n N : ℕ, 0 < n →
    N ≤ d*⌊α*(n:ℝ)⌋₊ → ∀ τ : ℝ, τ ≤ t →
      Scalar.Ready d H (Scalar.scale d 0 n N) τ ∧
        orderCost d * Scalar.scale d 0 n N * reserve d ≤ 1

theorem choose_setting (hd : 4 ≤ d) : ∃ H a t, Setting d H a t := by
  let H := 4 * orderCost d * reserve d
  have hc := one_le_cost d
  have hr := reserve_one d
  have he : orderCost d ≤ orderCost d * reserve d :=
    le_mul_of_one_le_right (by positivity) hr
  have hh : 1 ≤ H := by unfold H; linarith
  have hp := zero_lt_one.trans_le hh
  obtain ⟨η,hη,hy⟩ := choose_small d hh
  obtain ⟨a,ha,hb⟩ := choose_width hd (lt_min hη (inv_pos.mpr hp))
  refine ⟨H,a,η,hd,hh,ha,hη,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    unfold H
    nlinarith
  · rw [div_le_iff₀ hp]
    unfold H
    linarith
  · intro α hα he' n N hn hN τ ht
    obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp (hb α hα he' n N hn hN)
    refine ⟨hy _ _ hb₁ ht,?_⟩
    rw [← one_div,le_div_iff₀ hp] at hb₂
    have hz : 0 ≤ Scalar.scale d 0 n N := Real.sqrt_nonneg _
    unfold H at hb₂
    nlinarith [mul_nonneg hz (show 0 ≤ orderCost d * reserve d by positivity)]

variable {a : ℝ}

theorem Setting.valid (b : Setting d H a t) (hα : 0 < α) (ha : α ≤ a)
    (h : Data w u) (ht : loss w u ≤ t)
    (hp : 0 < N) (hn : N ≤ d*⌊α*(n:ℝ)⌋₊) :
    Valid w u N (Scalar.scale d 0 n N) H ∧
      orderCost d * Scalar.scale d 0 n N * reserve d ≤ 1 := by
  obtain ⟨x,y⟩ := b.small α hα ha n N h.frame.size hn _ ht
  exact ⟨⟨h,hp,rfl,x⟩,y⟩

end Tails

end

end ArrayPermanents
