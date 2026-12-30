module

public import SteinerMatchings.Local.Fixed

@[expose] public section

/-! Summing the errors in all sectors. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices Rows Budget

namespace Local

variable {n r R k j h p : ℕ} {w : Table (r+2) n} {v : Vec (Fin n)}
    {D : Finset (Fin n)} {α B t K e : ℝ}

def Accurate (r R : ℕ) (α t e : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ {w : Table (r+2) n} {v : Vec (Fin n)} {D k h p},
  Setting w v D R k h p t →
  ‖∑ j ∈ range (k+1), discrepancy w v D k p ⌊α*n⌋₊ j‖ ≤ e

theorem summation (hu : Scalar.Uniform (r+2) R (price r R) α t B)
    (hf : Scalar.Fixed (r+2) R (price r R) α) (hα : 0 < α) (hr : 2 ≤ r)
    (hb : 0 < B) (he : 0 < e) : ∃ N, Accurate r R α t e N := by
  obtain ⟨J,K,δ,hK,hδ,hcut⟩ := Series.convergence (r+2) B e (by omega) hb he
  obtain ⟨N,hN⟩ := first_orders hf hα hK hδ J
  refine ⟨N,?_⟩
  intro n hn w v D k h p g
  refine hcut k (discrepancy w v D k p ⌊α*n⌋₊) ((n:ℝ)*(1-value w v))
    (mul_nonneg (by positivity) (sub_nonneg.mpr g.data.le))
    (fun j _ => majorant g hu hb j) ?_
  exact fun hv j hj hj' => hN j hj' n hn g hv hj

theorem total_discrepancy (g : Setting w v D R k h p t) (α : ℝ) :
    ∑ j ∈ range (k+1), discrepancy w v D k p ⌊α*n⌋₊ j =
      (Scalar.units n p:ℂ) * Sectors.sector w D k h α v +
        (if p = 2 then Directions.charge w k v else 0) - (if p = 0 then 1 else 0) := by
  have hh : ∑ j ∈ range (k+1), (if j+p = 0 then (1:ℂ) else 0) =
      if p = 0 then 1 else 0 := by
    by_cases hp : p = 0
    · simp [hp]
    · have he (j : ℕ) : j + p ≠ 0 := by omega
      simp only [if_neg hp,if_neg (he _),sum_const_zero]
  rw [Rows.sector_eq D α g.data g.mode g.total]
  unfold discrepancy
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,hh]
  by_cases hp : p = 2
  · simp only [if_pos hp,Series.lead_sum]
  · simp only [if_neg hp,sum_const_zero]

theorem center (g : Setting w v D R k h 0 t) {N : ℕ} (hn : N ≤ n)
    (ha : Accurate r R α t e N) : ‖Sectors.sector w D k h α v - 1‖ ≤ e := by
  have he := ha n hn g
  rw [total_discrepancy g] at he
  simpa [Scalar.units] using he

theorem broad (g : Setting w v D R k h h t) {N : ℕ} (hn : N ≤ n)
    (ha : Accurate r R α t e N) (hh : 3 ≤ h) :
    (n:ℝ)*‖Sectors.sector w D k h α v‖ ≤ e := by
  have he := ha n hn g
  rw [total_discrepancy g] at he
  simpa only [Scalar.units,if_neg (by omega : h ≠ 0),if_neg (by omega : h ≠ 2),
    add_zero,sub_zero,Complex.ofReal_natCast,norm_mul,Complex.norm_natCast] using he

theorem boundary (g : Setting w v D R k h 2 t) {N : ℕ} (hn : N ≤ n)
    (ha : Accurate r R α t e N) :
    ‖(n:ℂ) * Sectors.sector w D k h α v + Directions.charge w k v‖ ≤ e := by
  have he := ha n hn g
  rw [total_discrepancy g] at he
  simpa [Scalar.units] using he

end Local

end

end SteinerMatchings
