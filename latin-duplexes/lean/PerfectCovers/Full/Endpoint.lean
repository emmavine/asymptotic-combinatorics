module

public import NearTransversals.BlockIntegral
public import NearTransversals.Chord
public import NearTransversals.ScaledStationary
public import NearTransversals.TestProjection
public import NearTransversals.CubicSplit
public import NearTransversals.WordBlocks
public import NearTransversals.PushLaw
public import NearTransversals.Histogram
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import NearTransversals.RootFilter
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import NearTransversals.MixedProfiles
public import NearTransversals.TableWeights
public import NearTransversals.MixedSector
public import NearTransversals.Extraction
public import NearTransversals.MarkExtraction
public import NearTransversals.Sectors

@[expose] public section

/-! Full-degree coefficient extraction and localization at the zero marker. Adapted from Extraction and Localization. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Geometry NearTransversals.Moments NearTransversals.Prox Filter

namespace Full

variable {n k : ℕ} {u : Point n} {ε : ℝ} {w : Array3 n} {p : Parameters}

theorem extract_endpoint (w : Array3 n) (hn' : 0 < n) (hk : k ≤ n) :
    pairing (partialForm w k) test =
      (k.factorial * (permanent w k:ℂ) / ((n:ℂ)^2)^k) * weight n k ^ 3 := by
  have hn := hn'
  rw [partial_ordered hn, pairing_sum _ orderedForm _ (fun v _ => ordered_poly hn v) test_poly,
    ← ordered_permanent, sum_div, sum_mul,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [ordered_pairing hk,mul_ite,mul_zero]

theorem endpoint_test (w : Array3 n) (hn' : 0 < n) (hk : k ≤ n) :
    (normalized w k:ℂ) = pairing (partialForm w k) test := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hd : (n.descFactorial k:ℂ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [extract_endpoint w hn' hk,normalized,latinFactor,NearTransversals.falling,Moments.weight]
  push_cast
  rw [← pow_mul, Nat.mul_comm 2 k,pow_mul]
  field_simp

end Full

end

end PerfectCovers
