module

public import PerfectCovers.Directions.Normal

@[expose] public section

/-! High stationary points on nearby lines must coincide up to phases. -/

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals.Contour NearTransversals.Prox NearTransversals.Geometry

namespace Directions

variable {n : ℕ} {u z q : Point n} {ε : ℝ} {w : Array3 n}

variable {m : ℝ}

theorem mass_pair (hw : Polystochastic w) (hm : ∀ i, normalMass u z i ≤ m) (i : Fin 3) :
    energy (doubleLift w i (normalPart u z)) ≤ m^2 := by
  rw [double_mass hw,sq]
  exact mul_le_mul (hm (i+1)) (hm (i+2)) (energy_nonneg _)
    ((energy_nonneg _).trans (hm i))

theorem normal_cubic (hw : Polystochastic w) (hn : 0 < n)
    (hm : ∀ i, normalMass u z i ≤ m) (hs : m ≤ 1/100) :
    ‖form w (normalPart u z)‖ ≤ m/10 := by
  have hp : 0 ≤ m := (energy_nonneg _).trans (hm 0)
  rw [← lift_form hw 0,← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  refine (herm_bound _ _).trans ?_
  rw [single_mass hw hn]
  exact (mul_le_mul ((hm 0).trans hs) (mass_pair hw hm _) (energy_nonneg _)
    (by norm_num)).trans_eq (by ring)

theorem normal_pair (hw : Polystochastic w) (hn : 0 < n) (hu : Peak w ε u)
    (hs : ε ≤ 1/10000) (hm : ∀ i, normalMass u z i ≤ m) (i : Fin 3) :
    ‖partialEval w i u (normalPart u z)‖ ≤ m/10 := by
  have hp : 0 ≤ m := (energy_nonneg _).trans (hm i)
  have he : ‖herm (deviation w i u) (doubleLift w i (normalPart u z))‖ ≤ m/20 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    exact (herm_bound _ _).trans ((mul_le_mul
      ((hu.dev_energy hw hn i).trans (show 2*ε ≤ 1/400 by linarith))
      (mass_pair hw hm i) (energy_nonneg _) (by norm_num)).trans_eq (by ring))
  have hz : herm (doubleLift w i u) (doubleLift w i (normalPart u z)) = 0 := by
    rw [double_inner hw, normal_orth hu.1.1, zero_mul]
  have hid : herm (deviation w i u) (doubleLift w i (normalPart u z)) =
      -((‖form w u‖:ℂ) * partialEval w i u (normalPart u z)) := by
    rw [← recombine w i u,herm_left] at hz
    have hh := eq_neg_of_add_eq_zero_right hz
    rw [hh,projection,← one_smul ℂ (doubleLift w i (normalPart u z)),herm_scale,
      Complex.conj_ofReal,mul_one]
    rfl
  rw [hid,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at he
  linarith only [he,mul_le_mul_of_nonneg_right
    (show 1/2 ≤ ‖form w u‖ by linarith [hu.1.2]) (norm_nonneg (partialEval w i u (normalPart u z)))]

theorem normal_vanishes (hw : Polystochastic w) (hn : 0 < n) (hu : Peak w ε u)
    (hz : Peak w ε z) (he : 0 ≤ ε) (hs : ε ≤ 1/10000) (hd : ¬ Apart ε u z) :
    ∀ j, normalMass u z j = 0 := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (normalMass u z) univ_nonempty
  let m := normalMass u z i
  have hm (j : Fin 3) : normalMass u z j ≤ m := hi j (mem_univ _)
  have hp : 0 ≤ m := energy_nonneg _
  have ht : m ≤ 1/100 := by
    rw [show m = 1 - ‖overlap u z i‖ ^ 2 from hu.1.1.perp_mass hz.1.1 i]
    refine (distance_sine hu.1.1 hz.1.1 i).trans
      ((pow_le_pow_left₀ (distance_nonneg _ _ _) (hu.neighbors hz hw hn he hd i) 2).trans ?_)
    rw [mul_pow,Real.sq_sqrt he]
    linarith
  have hb (j : Fin 3) :
      ‖overlap u z j * partialEval w j u (normalPart u z)‖ ≤ m/10 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (overlap_bound hu.1.1 hz.1.1 j)).trans (normal_pair hw hn hu hs hm j)
  have ha : ‖form w z‖ * m ≤ m/10 + m/10 + m/10 := by
    have hh := congrArg norm (projected_equation hw hu hz i)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at hh
    exact hh.le.trans ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (normal_cubic hw hn hm ht) (hb _))) (hb _)))
  have heq : m ≤ 0 := by
    linarith only [ha,mul_le_mul_of_nonneg_right
      (show 1/2 ≤ ‖form w z‖ by linarith [hz.1.2]) hp]
  exact fun j => le_antisymm ((hm j).trans heq) (energy_nonneg _)

end Directions

end

end PerfectCovers
