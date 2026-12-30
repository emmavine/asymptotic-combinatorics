module

public import SteinerMatchings.Local.Setting

@[expose] public section

/-! A bound for every order and a stronger estimate at bounded order. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows Budget

namespace Local

variable {n r R k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {α B t K e : ℝ}

theorem Setting.geometric (g : Setting w v D R k h p t)
    (hu : Scalar.Uniform (r+2) R (price r R) α t B)
    (hb : 0 < B) (h0 : 0 < j+p) :
    Scalar.units n p * ‖Rows.orderTerm w D k p ⌊α*n⌋₊ v j‖ ≤
    B * (1/2:ℝ)^j * damp (r+2) n (1-value w v) := by
  by_cases hl : j+p ≤ ⌊α*n⌋₊
  · obtain ⟨H,hy,hs⟩ := hu n j p _ g.data.order g.cases_free h0 hl
      (sub_nonneg.mpr g.data.le) g.high
    have hg : Valid w v R (j+p) (Scalar.scale (r+2) R n (j+p)) H D :=
      ⟨g.data,g.deleted,h0,rfl,hy⟩
    have hp := (gain_bounds hy.one h0).1
    have hd := damp_pos (r+2) n (1-value w v)
    refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_one.trans_le hp) j)
    refine (hg.common g.mode g.total g.many ⌊α*n⌋₊).trans ?_
    exact (mul_le_mul_of_nonneg_right hs hd.le).trans_eq (by ring)
  · rw [Rows.outside (lt_of_not_ge hl),norm_zero,mul_zero]
    exact mul_nonneg (by positivity) (damp_pos _ _ _).le

theorem fixed_setup (hf : Scalar.Fixed (r+2) R (price r R) α)
    (hK : 0 ≤ K) (he : 0 < e) (j : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {w : Table (r+2) n} {v : Vec (Fin n)} {D k h p t},
      Setting w v D R k h p t → (n:ℝ)*(1-value w v) ≤ K → 0 < j+p →
      ∀ s : Finset (Choice r j),
      (p ≤ 2 → ∀ u ∈ s, ∃ i, u i ≠ none ∨ v = Laws.center n) →
      Scalar.units n p * ‖∑ u ∈ s, Rows.item w D k p ⌊α*n⌋₊ v u‖ ≤ e := by
  obtain ⟨N,hN⟩ := hf j K e hK he
  refine ⟨N,?_⟩
  intro n hn w v D k h p t g hv h0 s hs
  by_cases hl : j+p ≤ ⌊α*n⌋₊
  · obtain ⟨H,hy,hz⟩ := hN n hn p _ g.cases_free h0 hl (sub_nonneg.mpr g.data.le) hv
    have hg : Valid w v R (j+p) (Scalar.scale (r+2) R n (j+p)) H D :=
      ⟨g.data,g.deleted,h0,rfl,hy⟩
    have hp : (0:ℝ) < if p ≤ 2 then H else 1 := by
      split
      · exact zero_lt_one.trans_le hy.one
      · exact zero_lt_one
    exact le_of_mul_le_mul_left ((hg.fixed g.mode g.total g.many _ s hs).trans
      (hz.trans_eq (mul_comm _ _))) hp
  · have hu (u : Choice r j) (_ : u ∈ s) : Rows.item w D k p ⌊α*n⌋₊ v u = 0 := by
      apply item_zero
      have := degree_ge w v p u
      omega
    rw [sum_eq_zero hu,norm_zero,mul_zero]
    exact he.le

end Local

end

end SteinerMatchings
