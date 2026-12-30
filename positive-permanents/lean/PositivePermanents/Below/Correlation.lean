module

public import PositivePermanents.Below.Variance

@[expose] public section

/-! Cauchy--Schwarz for centered products. -/

namespace PositivePermanents

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open ArrayPermanents Real

namespace Below

variable {d n : ℕ} {w : Weights d n} {u : Point d n} {σ : ℝ}

open Bundles NearTransversals.Contour SteinerMatchings
open NearTransversals (herm_self herm_bound)

theorem correlation (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w)
    (hu : ∀ i, ∑ t, u (i,t) = 0) (hs : ∀ i, ∑ t, ‖u (i,t)‖^2 = (n:ℝ)) :
    level w u ^ 2 ≤ second w - 1 := by
  have hh : unit (lower u) := by
    intro i
    simp only [energy,lower,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _),div_pow,sq_sqrt (Nat.cast_nonneg _),
      ← sum_div,hs]
    field_simp
  have he : energy (Laws.lift (lower u)) = 1 := by
    apply Complex.ofReal_injective
    rw [← herm_self,mixed_herm]
    simp only [herm_self,hh _,Complex.ofReal_one,prod_const_one]
  have hb := herm_bound (tensor (diff w)) (Laws.lift (lower u))
  rw [tensor_eval,form_eq hd hn,right_inv hn,remove_mean hd w hu,
    Gram.tensor_energy hd hn,variance hd hn hw,he,mul_one] at hb
  exact hb

theorem centered (hd : 0 < d) (hn : 0 < n) (hw : Polystochastic w) :
    CenteredBound w (√(second w - 1)) := by
  intro u hu hs
  exact le_sqrt_of_sq_le (correlation hd hn hw hu hs)

end Below

end

end PositivePermanents
