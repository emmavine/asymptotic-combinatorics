module

public import SteinerMatchings.Local.Orders
public import SteinerMatchings.Series.Conclusion

@[expose] public section

/-! A summable majorant and the exact exceptional contribution. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows Budget

namespace Local

variable {n r R k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {α B t K e : ℝ}

def tail (d j : ℕ) := ((d.choose 2:ℕ):ℝ)^j / j.factorial

theorem tail_pos (d j : ℕ) : 0 ≤ tail d j := by unfold tail; positivity

theorem lead_norm (h : Matrices.Data w v) (k j : ℕ) :
    ‖(Rows.lead w v k j:ℂ)‖ = Rows.lead w v k j := by
  have hp := h.pos
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  unfold Rows.lead
  positivity

theorem Setting.bound_lead (g : Setting w v D R k h p t) (hp : p = 2) (j : ℕ) :
    ‖(Rows.lead w v k j:ℂ)‖ ≤ tail (r+2) j * damp (r+2) n (1-value w v) := by
  rw [lead_norm g.data]
  exact Series.lead_bound g.data g.order (g.boundary hp).2.2 _

theorem majorant (g : Setting w v D R k h p t)
    (hu : Scalar.Uniform (r+2) R (price r R) α t B)
    (hb : 0 < B) (j : ℕ) :
    ‖discrepancy w v D k p ⌊α*n⌋₊ j‖ ≤
    Series.major (r+2) B j * damp (r+2) n (1-value w v) := by
  by_cases h0 : j+p=0
  · rw [discrepancy_zero g h0,norm_zero,Series.major]
    exact mul_nonneg (by positivity) (damp_pos _ _ _).le
  have he := g.geometric hu hb (Nat.pos_of_ne_zero h0)
  rw [discrepancy,if_neg h0,sub_zero,Series.major,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (units_nonneg _ _)]
    exact he
  · split
    · rename_i hp
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Series.signal_bound g.data)).trans
        (g.bound_lead hp j)
    · rw [norm_zero]
      exact mul_nonneg (tail_pos _ _) (damp_pos _ _ _).le

theorem diagonal_split (g : Setting w v D R k h 2 t) (hj : j ≤ k)
    {l : ℕ} (hl : 2*j+2 ≤ l) :
    discrepancy w v D k 2 l j =
    (n:ℂ) * (∑ u ∈ univ.erase (Rows.axial r j), Rows.item w D k 2 l v u) +
    (Rows.lead w v k j:ℂ) * ((n:ℂ) * Diagonal.moment j v + Diagonal.signal v) := by
  obtain ⟨hz,rfl,_⟩ := g.boundary rfl
  rw [discrepancy,Scalar.units,if_neg (by decide : (2:ℕ) ≠ 0),if_pos rfl,
    if_neg (by omega : j+2 ≠ 0),sub_zero,Complex.ofReal_natCast,Rows.orderTerm,
    ← add_sum_erase _ _ (mem_univ (Rows.axial r j)),axial_item g.data hz hj hl]
  ring

end Local

end

end SteinerMatchings
