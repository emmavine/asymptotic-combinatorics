module

public import LatinPlexes.Deficits.Flat
public import LatinPlexes.Skeleton

@[expose] public section

/-! Uniform control of the cost of all missed pairs. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals (Array3 Entry Polystochastic Diagonal diagonals latinFactor permanent kappa)
open Tensor Fibres

namespace Deficits

/-- Replacing the sum of inverse multiplicities by the unweighted count. -/
theorem remove_weights (hx : ExactLifts) (ho : HoleBound) : Unweight := by
  intro r hr h ε he
  by_cases hh : h ≤ 1
  · refine ⟨1,fun n hn L _ => ?_⟩
    have hk : h ≤ r*n := hh.trans (Nat.mul_pos hr hn)
    refine (discrepancy hx hk L).trans ?_
    rw [bad_empty hx hk hh, card_empty, Nat.cast_zero, mul_zero]
    exact (mul_pos he (Assembly.volume_pos hn hr (Nat.sub_le _ _))).le
  have hp : (0:ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos _
  let δ : ℝ := ε / (3*r*(h.factorial:ℝ)^3)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hm⟩ := ho h (by omega) δ hd
  refine ⟨max h M,fun n hn L hL => ?_⟩
  have hn' := Nat.le_mul_of_pos_left n hr
  have hk := ((le_max_left h M).trans hn).trans hn'
  have hu := hm (r*n) (((le_max_right h M).trans hn).trans hn') _ (flat_stochastic hr hL)
  have hn1 : 1 ≤ n := by omega
  have he' := union_bound hn1 hr (bucket_bound hr hL hd hu)
  refine (discrepancy hx hk L).trans ?_
  refine (mul_le_mul_of_nonneg_left he' (by positivity)).trans_eq ?_
  unfold δ
  field_simp

end Deficits

end

end LatinPlexes
