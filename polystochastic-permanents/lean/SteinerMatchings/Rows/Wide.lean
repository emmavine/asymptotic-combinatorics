module

public import SteinerMatchings.Rows.Masks

@[expose] public section

/-! Rows with three or more perpendicular positions. -/

namespace SteinerMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Contour NearTransversals.Prox Real Laws Directions Matrices

namespace Rows

variable {d n r : ℕ} {v z : Vec (Fin n)}

def wide (w : Table d n) (v : Vec (Fin n)) (s : Finset (Fin d)) (x : Word d n) : ℂ :=
  (Laws.density w x:ℂ) * ∏ j ∈ univ \ s, Directions.scaled v (x j)

theorem wide_eval (hn : 0 < n) (w : Table d n) (v z : Vec (Fin n)) (s : Finset (Fin d)) :
    Matrices.polynomial (wide w v s) s v z = mixed w v z s := by
  rw [Matrices.polynomial,mixed,scaled_eval hn]
  refine sum_congr rfl fun x _ => ?_
  have he : ∏ i, Directions.scaled (Laws.switch s (Sectors.across v z) v i) (x i) =
      (∏ i ∈ s, Sectors.cross v z (x i)) *
      ∏ i ∈ univ \ s, Directions.scaled v (x i) := by
    have hh := prod_piecewise univ s (fun i => Sectors.cross v z (x i))
      (fun i => Directions.scaled v (x i))
    simpa only [piecewise,Laws.switch,Directions.scaled,Sectors.cross,ite_apply,univ_inter,
      mul_ite] using hh
  rw [he,wide]
  ring

theorem wide_measure {w : Table (r+2) n} (h : Matrices.Data w v)
    {s : Finset (Fin (r+2))} (hs : 3 ≤ s.card) (N : ℕ) (H a : ℝ) :
    Exposure.Measure w N H a s (fun x => ‖wide w v s x‖) where
  nonneg _ := norm_nonneg _
  upper x := by
    have hn := h.order
    have hw := h.bal.nonneg x
    have he : 0 ≤ Laws.density w x := div_nonneg hw (by positivity)
    have hc : (univ \ s).card ≤ r+2 := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hp : (∏ j ∈ univ \ s, ‖Directions.scaled v (x j)‖) ≤ 2^(r+2) := by
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc)
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h.amp _)
    rw [wide,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,norm_prod,
      mul_right_comm,Laws.density,div_mul_cancel₀ _ (by positivity),mul_comm]
    have hl : (2:ℝ)^(r+2) ≤ Exposure.bound (r+2) := by
      unfold Exposure.bound
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul (hp.trans hl) (le_add_of_nonneg_right zero_le_one) hw (Exposure.bound_pos _).le
  small he := by omega
  gain _ _ he := by omega

end Rows

end

end SteinerMatchings
