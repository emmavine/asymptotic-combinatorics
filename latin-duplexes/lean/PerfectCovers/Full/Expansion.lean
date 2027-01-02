module

public import PerfectCovers.Full.TwinMass
public import NearTransversals.ScaledStationary
public import NearTransversals.WordBlocks
public import NearTransversals.RowKinds
public import NearTransversals.BlockIntegral
public import NearTransversals.Chord
public import NearTransversals.TestProjection
public import NearTransversals.CubicSplit
public import NearTransversals.Rescale
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import NearTransversals.MixedSector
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
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import NearTransversals.MixedProfiles
public import NearTransversals.TableWeights

@[expose] public section

/-! The endpoint expansion has no free positions. It applies also to the central axis. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Reveal NearTransversals.Words Real Filter

namespace Full

variable {n j k : ℕ} {u a : Point n} {lam β R : ℝ} {w : Array3 n}
    {p : Parameters} {s : Savings}

theorem full_profile (w : Array3 n) (lam : ℝ)
    (hj : j ≤ k) (hk : k = n) (z : Point n) :
    profileForm w u lam k j z =
      (∑ t, oriented w (scaled u) lam (remainder u z) (overlap u z) t)^j *
        (∏ i, overlap u z i)^(k-j) * freeForm z^(n-k) := by
  rw [profileForm,Fintype.sum_pow,sum_mul,sum_mul]
  exact sum_congr rfl fun r _ => by rw [profile_prod _ _ _ r hj hk.le,hk,Nat.sub_self,pow_zero,pow_zero]

theorem full_expansion (hf : Stationary w u lam) (hn : 0 < n)
    (hk : k = n) :
    partialForm w k = fun z => ∑ j ∈ range (k+1), ((k.choose j:ℂ) * (lam:ℂ)^(k-j)) *
      profileForm w u lam k j z := by
  funext z
  rw [partialForm,hf.split hn,add_pow,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [full_profile w lam (Nat.le_of_lt_succ (mem_range.mp hj)) hk,mul_pow]
  ring

end Full

end

end PerfectCovers
