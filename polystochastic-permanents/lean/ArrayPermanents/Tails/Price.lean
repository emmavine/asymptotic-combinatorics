module

public import ArrayPermanents.Tails.Scale

@[expose] public section

/-! The inverse power supplied by unused letters. -/

namespace ArrayPermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open SteinerMatchings Real Bundles Multi Layers Profiles Charges
open SteinerMatchings.Budget (damp)

namespace Tails

variable {d n k j l N r p : ℕ} {w : Weights d n} {u : Bundle d n}
    {β H τ C α t η δ : ℝ}

def cost (d r : ℕ) := (orderCost d * d * reserve d)^r

theorem cost_pos (hd : 4 ≤ d) (r : ℕ) : 0 < cost d r := by
  have hc := one_le_cost d
  have hr := reserve_one d
  have hp : 0 < d := by omega
  unfold cost
  positivity

theorem partial_price (hd : 4 ≤ d) (hn : 0 < n) (hN : 0 < j+p) (hr : r ≤ 2*d)
    (hp : r ≤ p) (hH : 1 ≤ H) (hs : β = Scalar.scale d 0 n (j+p))
    (h₁ : orderCost d / H * reserve d ≤ 1/2)
    (h₂ : orderCost d * β * reserve d ≤ 1) :
    √((n:ℝ)^r) * ((orderCost d / H)^j * (orderCost d * β)^p) ≤
      cost d r * (1/2)^j := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp
  have he := power_scale hd hn hN hr
  rw [← hs] at he
  have hb : 0 < β := hs.symm ▸ Budget.positive_scale hd hn hN
  have hc := one_le_cost d
  have ha := reserve_one d
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ j
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ q
  rw [one_pow] at h₄
  have h₅ := mul_le_mul h₃ h₄ (by positivity) (by positivity)
  rw [mul_one] at h₅
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₅ (Tails.cost_pos hd r).le)
  have h₆ := mul_le_mul_of_nonneg_right he
    (show 0 ≤ (orderCost d/H)^j * (orderCost d)^r * (orderCost d*β)^q by positivity)
  refine (le_trans ?_ h₆).trans_eq ?_
  · simp only [pow_add,mul_pow]
    exact le_of_eq (by ring)
  · simp only [cost,pow_add,mul_pow]
    ring

end Tails

end

end ArrayPermanents
