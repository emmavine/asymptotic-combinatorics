module

public import NearTransversals.CubicSplit
public import NearTransversals.MixedProfiles
public import NearTransversals.RootFilter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import NearTransversals.PushLaw
public import NearTransversals.Histogram
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Exact identification of a nonconstant sector and its uniform bound. -/

namespace NearTransversals

open Contour Finset
open scoped BigOperators Classical

noncomputable section

variable {n k j : ℕ} {u : Point n} {lam : ℝ} {w : Array3 n} {p : Parameters} {s : Savings}

def profileForm (w : Array3 n) (u : Point n) (lam : ℝ) (k j : ℕ) (z : Point n) :=
  ∑ r : Fin j → Choice3, rowForm w u lam (profile (n-k) r) z

theorem profileForm_poly (w : Array3 n) (u : Point n) (lam : ℝ) (k j : ℕ) :
    Contour.Poly (profileForm w u lam k j) := by
  unfold profileForm
  apply Contour.Poly.sum
  exact fun _ _ => rowForm_poly _ _ _ _

theorem profileForm_eval (hz : ZeroMeans u) (hn : 0 < n) (w : Array3 n) (lam : ℝ)
    (hj : j ≤ k) (hk : k ≤ n) (z : Point n) :
    profileForm w u lam k j z =
      (∑ t, oriented w (scaled u) lam (remainder u z) (overlap u z) t)^j *
        (∏ i, overlap u z i)^(k-j) * freeForm z^(n-k) := by
  rw [profileForm,Fintype.sum_pow,sum_mul,sum_mul]
  exact sum_congr rfl fun r _ => by rw [profile_prod _ _ _ r hj hk,hz.free_eval hn]

theorem Stationary.expansion (hf : Stationary w u lam) (hz : ZeroMeans u) (hn : 0 < n)
    (hk : k ≤ n) :
    partialForm w k = fun z => ∑ j ∈ range (k+1), ((k.choose j:ℂ) * (lam:ℂ)^(k-j)) *
      profileForm w u lam k j z := by
  funext z
  rw [partialForm,hf.split hn,add_pow,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [profileForm_eval hz hn w lam (Nat.le_of_lt_succ (mem_range.mp hj)) hk,mul_pow]
  ring

theorem param_cut (p : Parameters) (n : ℕ) : ⌊p.α*n⌋₊ ≤ n := by
  have he : p.α*n ≤ (n:ℝ) := mul_le_of_le_one_left (by positivity)
    (p.alpha_small.trans (by norm_num))
  exact Nat.floor_le_of_le he

end

end NearTransversals
