module

public import BlockLaws.Damping.Statement

@[expose] public section

/-!
# Multiplication of scalar estimates

No division by the transform at the origin is needed. The formulation
also applies to empty products.
-/

namespace BlockLaws.Damping

open Finset Transform Real

noncomputable section

variable {n k : ℕ} {ι : Type} [Fintype ι] {r : Colour k → ℝ}
    {F : Fin n → Colour k → ι → ℝ} {w t : ι → ℝ}

theorem raw_product (r : Colour k → ℝ) (F : Fin n → Colour k → ι → ℝ)
    (w t : ι → ℝ) :
    raw r F w t =
      ∏ z, factor r (fun c => w ⬝ᵥ F z c) (fun c => t ⬝ᵥ F z c) := rfl

theorem raw_at_zero (r : Colour k → ℝ) (F : Fin n → Colour k → ι → ℝ)
    (w : ι → ℝ) :
    raw r F w 0 = ∏ z, factor r (fun c => w ⬝ᵥ F z c) 0 := by
  rw [raw_product]
  apply prod_congr rfl
  intro z _
  congr 1
  funext c
  simp

theorem product_bound (g : Fin n → ℝ) (d : ℝ)
    (he : ∀ z, ‖factor r (fun c => w ⬝ᵥ F z c) (fun c => t ⬝ᵥ F z c)‖ ≤
      ‖factor r (fun c => w ⬝ᵥ F z c) 0‖ * exp (-g z / d)) :
    ‖raw r F w t‖ ≤ ‖raw r F w 0‖ * exp (-(∑ z, g z) / d) := by
  rw [raw_at_zero,raw_product,norm_prod,norm_prod]
  refine (prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _) (fun z _ => he z)).trans_eq ?_
  rw [prod_mul_distrib,← exp_sum]
  simp only [div_eq_mul_inv,← sum_mul,sum_neg_distrib]

theorem of_scalar (hs : ScalarDamping) : Transform.Damping := by
  constructor
  · intro n k ι _ r F w h hr hh hm hw t c
    exact product_bound (fun z => 1 - cos (t ⬝ᵥ F z (some c) - t ⬝ᵥ F z none)) (4*h^2)
      (fun z => hs.one hr hh hm (hw z) (fun a => t ⬝ᵥ F z a) (some c) none (by simp))
  · intro n k ι _ r F w t hr hc hw ht
    exact product_bound (fun z => avg r (fun c => (t ⬝ᵥ F z c)^2)) 64
      (fun z => hs.all hr (hc z t) (hw z) (ht z))

end
end BlockLaws.Damping
