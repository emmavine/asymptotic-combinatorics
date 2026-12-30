module

public import NearTransversals.Peak
public import NearTransversals.CubicSplit

@[expose] public section

/-! The overlap dichotomy and exact vanishing of the means away from the constant line. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {u z : Point n} {w : Array3 n} {ε : ℝ}

def Apart (ε : ℝ) (u z : Point n) := ∀ i, ‖overlap u z i‖ ≤ 12*ε

theorem Apart.flip (h : Apart ε u z) : Apart ε z u := by
  intro i
  rw [overlap_flip,Complex.norm_conj]
  exact h i

theorem peak_center (hw : Polystochastic w) (hn : 0 < n) (he : 0 ≤ ε) :
    Peak w ε (center n) :=
  peak_of_stationary hn (Stationary.center hw hn) (by linarith)

theorem Peak.neighbors (hu : Peak w ε u) (hz : Peak w ε z) (hw : Polystochastic w)
    (hn : 0 < n) (he : 0 ≤ ε) (hd : ¬ Apart ε u z) (j : Fin 3) :
    distance u z j ≤ 6*√ε := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => ‖overlap u z i‖) univ_nonempty
  have hh : 12*ε < ‖overlap u z i‖ := lt_of_not_ge fun h => hd fun t =>
    (hi t (mem_univ t)).trans h
  have hm := hu.compare hz hw hn he i
  have hb := mul_le_mul (hi (i+1) (mem_univ _)) (hi (i+2) (mem_univ _))
    (norm_nonneg _) (norm_nonneg _)
  have hc : 1-12*ε ≤ ‖overlap u z i‖ := by
    by_cases ht : ‖overlap u z i‖ ≤ 1/2
    · nlinarith only [hm,hb,hh,mul_le_mul_of_nonneg_right ht (norm_nonneg (overlap u z i))]
    · have hp := sub_nonneg.mpr (overlap_bound hu.1.1 hz.1.1 i)
      nlinarith only [hm,hb,mul_le_mul_of_nonneg_right (le_of_not_ge ht) hp]
  have hl : 1-18*ε ≤ ‖overlap u z j‖ := by
    rcases cyclic_places i j with rfl | rfl | rfl
    · linarith
    · linarith only [hm,hc,mul_le_of_le_one_right (norm_nonneg (overlap u z (i+1)))
        (overlap_bound hu.1.1 hz.1.1 (i+2))]
    · linarith only [hm,hc,mul_le_of_le_one_left (norm_nonneg (overlap u z (i+2)))
        (overlap_bound hu.1.1 hz.1.1 (i+1))]
  rw [← sq_le_sq₀ (distance_nonneg _ _ _) (by positivity),distance_sq hu.1.1 hz.1.1,
    mul_pow,sq_sqrt he]
  linarith

theorem center_lifts (w : Array3 n) (i : Fin 3) :
    singleLift w i (center n) = doubleLift w i (center n) := by
  funext v
  simp [singleLift,doubleLift,center,div_eq_mul_inv]

theorem Peak.mean_relation (hu : Peak w ε u) (hw : Polystochastic w) (i : Fin 3) :
    ‖form w u‖ * ‖overlap (center n) u i‖ =
      ‖overlap (center n) u (i+1)‖ * ‖overlap (center n) u (i+2)‖ := by
  have hh := lift_stationary hw hu.2 i (center n)
  rw [center_lifts,double_inner hw] at hh
  have he := congrArg norm hh.symm
  rwa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    Complex.norm_conj,norm_mul] at he

theorem Peak.zero_means (hu : Peak w ε u) (hw : Polystochastic w) (hn : 0 < n)
    (hs : ε ≤ 1/100) (ha : Apart ε (center n) u) : ZeroMeans u := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => ‖overlap (center n) u i‖) univ_nonempty
  have hm := hu.mean_relation hw i
  have hb := mul_le_mul (hi (i+1) (mem_univ _)) (ha (i+2))
    (norm_nonneg _) (norm_nonneg _)
  have hd : ‖overlap (center n) u i‖ ≤ 0 := by
    by_contra! h
    linarith only [hm,hb,mul_lt_mul_of_pos_right (show 12*ε < ‖form w u‖ by
      linarith [hu.1.2]) h]
  intro j
  have hj := norm_le_zero_iff.mp ((hi j (mem_univ _)).trans hd)
  simp only [overlap,center,← mul_sum] at hj
  exact (mul_eq_zero.mp hj).resolve_left (by simp [sqrt_complex_ne hn])

end

end NearTransversals.Geometry
