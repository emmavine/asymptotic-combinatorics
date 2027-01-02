module

public import NearTransversals.WordBlocks
public import NearTransversals.PushLaw
public import NearTransversals.Histogram
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
public import NearTransversals.RootFilter
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.ExponentialBounds
public import NearTransversals.TaggedLaw
public import NearTransversals.Sectors

@[expose] public section

/-! The component laws of a three-dimensional polystochastic array. -/

namespace NearTransversals

open Finset
open scoped BigOperators Classical

noncomputable section

open Reveal

variable {n : ℕ} {w : Array3 n}

def tableMeasure (w : Array3 n) := push (probability w) (tagged univ)

theorem tagged_injective : Function.Injective (tagged (n := n) univ) := by
  intro u v huv
  funext i
  have hh : (i,v i) ∈ tagged univ u := huv.symm ▸ (by simp : (i,v i) ∈ tagged univ v)
  exact (mem_tagged.mp hh).2

theorem measure_tagged (w : Array3 n) (v : Box n) :
    tableMeasure w (tagged univ v) = probability w v := by
  simp [tableMeasure,push,tagged_injective.eq_iff]

theorem Polystochastic.measure_le (hw : Polystochastic w) (S : Finset (Coord n)) :
    tableMeasure w S ≤ 6/(n:ℝ)^2 := by
  by_cases he : tableMeasure w S = 0
  · rw [he]; positivity
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero (show
    (∑ v, if tagged univ v = S then probability w v else 0) ≠ 0 from he)
  split at hv
  · subst S
    rw [measure_tagged,probability]
    exact div_le_div_of_nonneg_right ((hw.raw_le v).trans (by norm_num)) (sq_nonneg _)
  · contradiction

end

end NearTransversals
