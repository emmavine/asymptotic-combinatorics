module

public import NearTransversals.CubicSplit
public import NearTransversals.MixedSum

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

theorem Stationary.mixed_eq (hf : Stationary w u lam) (hz : ZeroMeans u) (hk : k < n)
    (p : Parameters) :
    part w k p.α u = mixedSum w (scaled u) lam k ⌊p.α*n⌋₊ := by
  have hn := Nat.zero_lt_of_lt hk
  rw [part,hf.expansion hz hn hk.le,
    pairing_sum _ (profileForm w u lam k) _ (fun j _ => profileForm_poly _ _ _ _ j)
      (sector_poly _ _),mixedSum]
  refine sum_congr rfl fun j _ => ?_
  unfold profileForm
  have he := pairing_sum (univ : Finset (Fin j → Choice3))
    (fun r => rowForm w u lam (profile (n-k) r)) (fun _ => 1)
    (fun r _ => rowForm_poly _ _ _ _) (sector_poly p.α u)
  simp only [one_mul] at he
  rw [he,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [rowForm_sector hn _ hf.1 _ _ _ (param_cut _ _),mixedItem,mul_ite,mul_zero]

theorem stationary_mixed (hf : Stationary w u lam) (hw : Polystochastic w) (hz : ZeroMeans u)
    (hk : k < n) (hs : s.Fits p.α p.ε) (hl : 1-p.ε ≤ lam) :
    ‖part w k p.α u‖ ≤ 2*s.cost / ((n:ℝ)*Real.sqrt n) := by
  rw [hf.mixed_eq hz hk p]
  exact (hf.frame (Nat.zero_lt_of_lt hk)).mixed_near hw hs hl hk

theorem stationary_mixed_refined (hf : Stationary w u lam) (hw : Polystochastic w)
    (hz : ZeroMeans u) (hk : k < n) (hh : 4 ≤ 3*(n-k)) (hs : s.Fits p.α p.ε)
    (hl : 1-p.ε ≤ lam) : ‖part w k p.α u‖ ≤ 2*s.cost / (n:ℝ)^2 := by
  rw [hf.mixed_eq hz hk p]
  have he := (hf.frame (Nat.zero_lt_of_lt hk)).mixed_bound hw hs hl hk (le_refl 4) hh
  rwa [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)] at he

theorem mixed_sector (hs : s.Fits p.α p.ε) (hc : 2*s.cost ≤ p.C) : MixedSector AllSizes p := by
  intro n _ w hw k hk _ u hz lam hl hf
  exact (stationary_mixed hf hw hz hk hs hl).trans (div_le_div_of_nonneg_right hc (by positivity))

end

end NearTransversals
