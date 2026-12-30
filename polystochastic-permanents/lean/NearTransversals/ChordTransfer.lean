module

public import NearTransversals.Lifts

@[expose] public section

/-! Comparison of any two triples of near-maximal value, without critical point assumptions. -/

namespace NearTransversals.Geometry

open Contour Prox Finset Real
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n : ℕ} {u z v : Point n} {w : Array3 n} {ε : ℝ}

def High (w : Array3 n) (ε : ℝ) (u : Point n) := UnitBlocks u ∧ 1-ε ≤ ‖form w u‖

def distance (u v : Point n) (i : Fin 3) := gap ‖overlap u v i‖

theorem distance_nonneg (u v : Point n) (i : Fin 3) : 0 ≤ distance u v i := gap_nonneg _

theorem distance_flip (u v : Point n) (i : Fin 3) : distance v u i = distance u v i := by
  rw [distance,overlap_flip,Complex.norm_conj,distance]

theorem distance_sq (hu : UnitBlocks u) (hv : UnitBlocks v) (i : Fin 3) :
    distance u v i ^ 2 = 2-2*‖overlap u v i‖ := gap_sq (overlap_bound hu hv i)

theorem distance_triangle (hu : UnitBlocks u) (hv : UnitBlocks v) (hz : UnitBlocks z)
    (i : Fin 3) : distance u z i ≤ distance u v i + distance v z i :=
  triangle (x := block u i) (y := block v i) (z := block z i) (hu i) (hv i) (hz i)

theorem distance_sine (hu : UnitBlocks u) (hz : UnitBlocks z) (i : Fin 3) :
    1 - ‖overlap u z i‖^2 ≤ distance u z i ^ 2 := by
  rw [distance_sq hu hz]
  linarith [sq_nonneg (1 - ‖overlap u z i‖)]

theorem High.gap_bound (hu : High w ε u) (he : 0 ≤ ε) :
    gap ‖form w u‖ ≤ 17/12 * √ε := by
  refine (gap_anti hu.2).trans ?_
  rw [← sq_le_sq₀ (gap_nonneg _) (by positivity),gap_sq (by linarith),mul_pow,sq_sqrt he]
  linarith

theorem High.transfer (hu : High w ε u) (hz : High w ε z) (hw : Polystochastic w)
    (hn : 0 < n) (he : 0 ≤ ε) (i : Fin 3) :
    gap (‖overlap u z (i+1)‖ * ‖overlap u z (i+2)‖) ≤ distance u z i + 17/6*√ε := by
  have ha := single_unit hw hn hu.1 i
  have hb := double_unit hw hu.1 i
  have hc := single_unit hw hn hz.1 i
  have hd := double_unit hw hz.1 i
  have hh := triangle hb ha hd
  rw [double_inner hw,norm_mul,herm_swap (doubleLift w i u),Complex.norm_conj,lift_form hw] at hh
  have hk := triangle ha hc hd
  rw [single_inner hw hn,Complex.norm_conj,lift_form hw] at hk
  unfold distance
  linarith only [hh,hk,hu.gap_bound he,hz.gap_bound he]

theorem gap_square_gain {a : ℝ} (hl : 24/25 ≤ a) (hu : a ≤ 1) :
    7/5 * gap a ≤ gap (a*a) := by
  have hh := gap_nonneg a
  rw [← sq_le_sq₀ (by positivity) (gap_nonneg _),mul_pow,gap_sq hu,
    gap_sq (mul_le_one₀ hu (by linarith) hu)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem cyclic_places (i j : Fin 3) : j = i ∨ j = i+1 ∨ j = i+2 := by
  fin_cases i <;> fin_cases j <;> decide

theorem High.close (hu : High w ε u) (hz : High w ε z) (hw : Polystochastic w)
    (hn : 0 < n) (he : 0 ≤ ε) (hf : ∃ i, 24/25 ≤ ‖overlap u z i‖) (j : Fin 3) :
    distance u z j ≤ 10*√ε := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => ‖overlap u z i‖) univ_nonempty
  obtain ⟨t,ht⟩ := hf
  have hg := gap_square_gain (ht.trans (hi t (mem_univ t))) (overlap_bound hu.1 hz.1 i)
  have hc := gap_anti (mul_le_mul (hi (i+1) (mem_univ _)) (hi (i+2) (mem_univ _))
    (norm_nonneg _) (norm_nonneg _))
  have hb := hu.transfer hz hw hn he i
  have hx : distance u z i ≤ 85/12 * √ε := by
    unfold distance at hb ⊢
    linarith only [hg,hc,hb]
  have hy : gap (‖overlap u z (i+1)‖ * ‖overlap u z (i+2)‖) ≤ 10*√ε := by
    linarith only [hx,hb,sqrt_nonneg ε]
  rcases cyclic_places i j with rfl | rfl | rfl
  · linarith only [hx,sqrt_nonneg ε]
  · exact (gap_anti (mul_le_of_le_one_right (norm_nonneg _) (overlap_bound hu.1 hz.1 _))).trans hy
  · exact (gap_anti (mul_le_of_le_one_left (norm_nonneg _) (overlap_bound hu.1 hz.1 _))).trans hy

end

end NearTransversals.Geometry
