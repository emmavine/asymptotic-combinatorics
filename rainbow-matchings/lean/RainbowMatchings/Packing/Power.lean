module

public import RainbowMatchings.Packing.Weights
public import RainbowMatchings.Model.Move

@[expose] public section

/-! The value of a deformed pure power against the square-free test. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model Reading Function

namespace Packing

variable {n j m : ℕ} {s : Fin n} {v : Fin j → Tile n}

def eval (U : Tile n → ℂ) (u : PairVec n) :=
  ∑ e, U e * ((letter (blocks u 0) e.1 * letter (blocks u 0) e.2.1) *
    letter (blocks u 1) e.2.2)

def weightedPower (s : Fin n) (U : Tile n → ℂ) (m j : ℕ) (u : PairVec n) :=
  eval U u ^ j * fixed s u ^ (m-j) * Laws.linear (blocks u 1)^m

theorem expansion (hm : n = 2*m) (hj : j ≤ m) (s : Fin n) (U : Tile n → ℂ) :
    weightedPower s U m j = ordered s U m j := by
  funext u
  rw [weightedPower,eval,Fintype.sum_pow,sum_mul,sum_mul,ordered]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_mul_distrib,prod_mul_distrib]
  unfold word edges cword labels fixed
  rw [mul_pow,← pow_mul,show n-2*j = 2*(m-j) by omega]
  ring

theorem evaluate (hm : n = 2*m) (hj : j ≤ m) {U : Tile n → ℂ} (hb : Supported s U) :
    ArrayPermanents.Multi.pair (weightedPower s U m j) ArrayPermanents.Multi.test =
      (j.factorial:ℂ) * (∑ F ∈ packings s j, ∏ e ∈ F, U e) * readFactor n m j := by
  rw [expansion hm hj]
  exact ordered_read hm hj hb

end Packing

end

end RainbowMatchings
