module

public import LatinPlexes.Deficits.Missing

@[expose] public section

/-! The contribution of all exceptional lifts and the total factorial discrepancy. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Tensor Fibres

namespace Deficits

variable {n r k h : ℕ} {L : Square n} {S : Finset (Cell n)} {D : Finset (Entry (r*n))}

theorem union_bound (hn : 1 ≤ n) (hr : 1 ≤ r) {B : ℝ}
    (hu : ∀ u, ((r*n:ℕ) : ℝ) * ((bucket L r k u).card : ℝ) ≤ B) :
    ((bad L r k).card : ℝ) ≤ 3*(r:ℝ)*B := by
  have hc : ((bad L r k).card : ℝ) ≤ ∑ u, ((bucket L r k u).card : ℝ) := by
    exact_mod_cast (card_le_card (cover L r k)).trans card_biUnion_le
  have hp : (0:ℝ) < ((r*n:ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr hn
  apply le_of_mul_le_mul_left _ hp
  refine (mul_le_mul_of_nonneg_left hc hp.le).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _u : Choice n r, B := sum_le_sum fun u _ => hu u
    _ = _ := by
      simp only [Choice,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin]
      push_cast
      ring

theorem discrepancy (hx : ExactLifts) (hk : h ≤ r*n) (L : Square n) :
    |(count L r (r*n-h) : ℝ) * (r.factorial : ℝ)^(3*n) - (simple L r (r*n-h)).card| ≤
      (h.factorial : ℝ)^3 * (bad L r (r*n-h)).card := by
  let k := r*n-h
  obtain ⟨hb,he⟩ := hx n r k L
  have hs : (count L r k : ℝ) * (r.factorial : ℝ)^(3*n) =
      ∑ D ∈ simple L r k, (cost L r (D.image cell) : ℝ) := by exact_mod_cast he.symm
  have ha : ((simple L r k).card : ℝ) = ∑ _D ∈ simple L r k, (1:ℝ) := by simp
  rw [hs,ha,← sum_sub_distrib]
  calc
    _ ≤ ∑ D ∈ simple L r k, |(cost L r (D.image cell) : ℝ) - 1| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ D ∈ simple L r k, if cost L r (D.image cell) ≠ 1 then
        (h.factorial : ℝ)^3 else 0 := by
      refine sum_le_sum fun D hD => ?_
      split
      · have hlo : (1:ℝ) ≤ cost L r (D.image cell) := by exact_mod_cast cost_pos _ _ _
        have hup : (cost L r (D.image cell) : ℝ) ≤ (h.factorial : ℝ)^3 := by
          exact_mod_cast cost_bound hk (hb D hD)
        rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
        linarith
      next h => simp [not_not.mp h]
    _ = _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

theorem bad_empty (hx : ExactLifts) (hk : h ≤ r*n) (hh : h ≤ 1) (L : Square n) :
    bad L r (r*n-h) = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro D hd hc
  exact hc (small_cost hk ((hx n r (r*n-h) L).1 D hd) hh)

end Deficits

end

end LatinPlexes
