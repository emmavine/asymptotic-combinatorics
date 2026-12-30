module

public import PerfectCovers.Stability.Angles
public import PerfectCovers.Stability.Columns

@[expose] public section

/-! Pointwise phase rounding preserves the required near-orthogonality and Latin constraint. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Geometry

namespace Stability

variable {n : ℕ} {L : Square n} {κ : ℝ}

variable {u : Point n}

theorem graph_mean (a : Point n) :
    ∑ v, probability (graph L) v * ‖boxProd a v - 1‖^2 =
    (∑ x, ∑ y, ‖a (0,x)*a (1,y)*a (2,L x y)-1‖^2)/(n:ℝ)^2 := by
  rw [box_sum 0,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (L x y)]
  · rw [boxProd_put]
    change (if L x y = L x y then (1:ℝ) else 0)/(n:ℝ)^2 *
      ‖a (0,x)*a (1,y)*a (2,L x y)-1‖^2 = _
    rw [if_pos rfl,one_div,div_eq_inv_mul]
  · intro z _ h
    have hz : raw (graph L) (put 0 x y z) = 0 := if_neg (Ne.symm h)
    rw [probability,hz,zero_div,zero_mul]
  · simp

theorem graph_loss (hn : 0 < n) (hL : IsLatin L) (hk : κ ≤ n/4)
    (hu : Peak (graph L) (κ/n) u) :
    ∑ x, ∑ y, ‖conj (unit (scaled u (2,L x y))) -
      unit (scaled u (0,x))*unit (scaled u (1,y))‖^2 ≤ 120*κ*n := by
  have he := Full.mean_phase_sq (hu.2.frame hn) (graph_polystochastic hL) (level hn hk hu)
  rw [graph_mean,div_le_iff₀ (by positivity)] at he
  calc
    _ ≤ ∑ x, ∑ y, 4*‖scaled u (0,x)*scaled u (1,y)*scaled u (2,L x y)-1‖^2 :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => triple _ _ _
    _ ≤ _ := by
      simp only [← mul_sum]
      linarith only [he, mul_le_mul_of_nonneg_right (peak_scale hn hu) (Nat.cast_nonneg n)]

variable {I : Type} [Fintype I]

def extract (p : I → Point n) : Phases I n where
  f i x := unit (scaled (p i) (0,x))
  g i y := unit (scaled (p i) (1,y))
  h i z := conj (unit (scaled (p i) (2,z)))
  f_unit _ _ := norm_unit _
  g_unit _ _ := norm_unit _
  h_unit _ _ := (Complex.norm_conj _).trans (norm_unit _)

theorem extracted (p : I → Point n) (hn : 0 < n) (hL : IsLatin L) (hk : κ ≤ n/4)
    (hc : 9*n ≤ 10*Fintype.card I)
    (hp : ∀ i, Peak (graph L) (κ/n) (p i)) (ha : ∀ i j, i ≠ j → Apart (κ/n) (p i) (p j)) :
    Accurate L (extract p) κ where
  size := hc
  corr i j h := overlap_unit hn hL hk (hp i) (hp j) (ha _ _ h) 1
  loss := by
    unfold rowLoss
    rw [sum_comm]
    refine (sum_le_sum (s := univ) (fun i _ => graph_loss hn hL hk (hp i))).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    ring

theorem phases_of_peaks (hn : 0 < n) (hL : IsLatin L) (hk : 0 < κ)
    (hs : κ ≤ 1/1000000) (hp : ManyPeaks L κ) : ManyPhases L κ := by
  obtain ⟨A,hc,hp,ha⟩ := hp
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let p := fun i : A => i.val
  have h : Accurate L (extract p) κ := extracted p hn hL (by linarith) (by simpa using hc)
    (fun i => hp _ i.property)
    (fun i j he => ha _ i.property _ j.property (fun e => he (Subtype.ext e)))
  exact ⟨A,inferInstance,extract p,h,separate _ hk.le hs h⟩

end Stability

end

end PerfectCovers
