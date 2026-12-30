module

public import PerfectCovers.Full.PairedError
public import NearTransversals.MixedSector
public import NearTransversals.ConstantSector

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

theorem full_mixed (hf : Stationary w u lam) (hn : 0 < n)
    (p : Parameters) :
    part w n p.α u = mixedSum w (scaled u) lam n ⌊p.α*n⌋₊ := by
  rw [part,full_expansion hf hn rfl,
    pairing_sum _ (profileForm w u lam n) _ (fun j _ => profileForm_poly _ _ _ _ j)
      (sector_poly _ _),mixedSum]
  refine sum_congr rfl fun j _ => ?_
  unfold profileForm
  have he := pairing_sum (univ : Finset (Fin j → Choice3))
    (fun r => rowForm w u lam (profile (n-n) r)) (fun _ => 1)
    (fun r _ => rowForm_poly _ _ _ _) (sector_poly p.α u)
  simp only [one_mul] at he
  rw [he,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [rowForm_sector hn _ hf.1 _ _ _ (param_cut _ _),mixedItem,mul_ite,mul_zero]

theorem central_sum (hw : Polystochastic w) (hn : 0 < n) (p : Parameters) :
    part w n p.α (center n) = constantSum w n ⌊p.α*n⌋₊ := by
  rw [part,constant_expansion hw hn le_rfl,
    pairing_sum _ (fun j => rowForm w (center n) 1 (fullRows j)) _
      (fun j _ => rowForm_poly _ _ _ _) (sector_poly _ _),constantSum]
  refine sum_congr rfl fun j _ => ?_
  simp only [rowForm_sector hn _ (unit_center hn) _ _ _ (param_cut _ _),pass_full,scaled_center hn,
    constantItem,constantMean,mul_ite,mul_zero]

theorem central_bound (hs : s.Fits p.α p.ε) (hw : Polystochastic w) (hn : 0 < n) :
    ‖part w n p.α (center n) - (leading w n : ℂ)‖ ≤ constantCost s p.α / n := by
  have hp := hw.table_source hn
  obtain ⟨hl,hu⟩ := floor_cut_bounds p n
  rw [central_sum hw hn p,← table_leading]
  simp only [constantSum,constantItem,constant_word_mean]
  exact hp.estimate hs p.alpha_pos p.epsilon_pos.le le_rfl hl hu

def multiplier (u : Point n) (lam : ℝ) : ℂ := (lam:ℂ)^n * Z u

def itemDiff (w : Array3 n) (u : Point n) (lam : ℝ) (m j : ℕ) (r : Fin j → Choice3) : ℂ :=
  mixedItem w (scaled u) lam n m j r -
    multiplier u lam * mixedItem w (fun _ => 1) 1 n m j r

theorem row_empty {I : Type*} [Fintype I] [DecidableEq I] [IsEmpty I]
    (w : Array3 n) (a : Point n) (lam : ℝ) (K : I → Kind) :
    rowMean w a lam K = ∏ x, conj (a x) := by
  have he (v : I → Box n) : rowWord a K v = ∏ x, conj (a x) := by
    have hh (i : Fin 3) : occurrences (fun j => (K j).places) i = ∅ := by
      simp [occurrences]
    simp only [rowWord,hh,show ∀ i, hist ∅ (fun j => v j i) = (fun _ => 0) by
      intro i; funext x; exact hist_empty _ _, projected_empty,Fintype.prod_prod_type,Reveal.slice]
    rfl
  simp [rowMean,he,Fintype.sum_unique]

theorem itemDiff_zero (w : Array3 n) (u : Point n) (lam : ℝ) (m : ℕ) (r : Fin 0 → Choice3) :
    itemDiff w u lam m 0 r = 0 := by
  rw [itemDiff, mixedItem,mixedItem,Nat.sub_self]
  split
  · rw [row_empty,row_empty,product_scaled]
    simp [multiplier]
  · simp

end Full

end

end PerfectCovers
