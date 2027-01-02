module

public import Duplex.Localize.Geometry

@[expose] public section

/-!
# The test and the means of the amplitudes

The test is at most the product of the powers of the means. When the perpendicular part is multiplied by a small number, the mean
of a block grows by little, for an axis with amplitudes near one.
-/

namespace Duplex.Localize
open Finset Duplex.Words Duplex.Gains Duplex.Points Duplex.Signs NearTransversals NearTransversals.Contour
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {u v : Vect m}

lemma test_mean (hm : 0 < m) (z : Point m) : ‖test z‖ ≤ (∏ i, mean (spread z) i) ^ m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [test, norm_prod, ← prod_pow]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_prod]
  have := product_mean (x := fun x : Fin m => ‖(√(m : ℝ) : ℂ) * z (i, x)‖) fun _ => norm_nonneg _
  rw [Fintype.card_fin] at this
  exact this

lemma spread_point (hm : 0 < m) (u : Vect m) : spread (point u) = u := by
  funext i a
  exact congrFun (scaled_point hm u) (i, a)

lemma mean_le_one (hm : 0 < m) (hu : Unit u) (i : Fin 3) : mean u i ≤ 1 := by
  have h1 := centred_size hm hu i
  have h2 := mean_nonneg u i
  nlinarith [sq_nonneg (size (centred u i))]

/-- The overlap is below the mean of the amplitudes, up to the variation of the amplitudes of the axis. -/
lemma overlap_mean (hm : 0 < m) (hu : Unit u) (hv : Unit v) {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : 2 * deficit v ≤ ρ ^ 2) (i : Fin 3) :
    ‖overlap (point v) (point u) i‖ ≤ mean u i + ρ := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have e : overlap (point v) (point u) i = (∑ a, conj (v i a) * u i a) / m := by
    rw [overlap, sum_div]
    refine sum_congr rfl fun a _ => ?_
    simp only [point]
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq, sqrt_sq_complex]
  have h1 : ‖overlap (point v) (point u) i‖ ≤ (∑ a, ‖v i a‖ * ‖u i a‖) / m := by
    rw [e, norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans_eq ?_) hm'.le
    exact sum_congr rfl fun a _ => by rw [norm_mul, Complex.norm_conj]
  have h2 : (∑ a, ‖v i a‖ * ‖u i a‖) / m ≤ mean u i + (∑ a, ‖((‖v i a‖ - 1 : ℝ) : ℂ)‖ * ‖u i a‖) / m := by
    rw [mean, ← add_div, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) hm'.le
    rw [Complex.norm_real, Real.norm_eq_abs]
    nlinarith [le_abs_self (‖v i a‖ - 1), norm_nonneg (u i a)]
  have h3 := mean_mul_le (fun a => ((‖v i a‖ - 1 : ℝ) : ℂ)) (u i)
  have h4 : size (fun a => ((‖v i a‖ - 1 : ℝ) : ℂ)) ≤ ρ := by
    refine size_le_of _ hρ (le_trans (le_of_eq ?_) ((amplitude_error hm hv i).trans hd))
    congr 1
    exact sum_congr rfl fun a _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [(unit_iff hm u).mp hu i, mul_one] at h3
  linarith

/-- The means of a dilated point. -/
theorem mean_dilate (hm : 0 < m) (hu : Unit u) (hv : Unit v) {ρ : ℝ} (hρ : 0 ≤ ρ) (hd : 2 * deficit v ≤ ρ ^ 2) (s : ℂ) (i : Fin 3) :
    mean (spread (dilate (point v) s (point u))) i ≤ mean u i + ρ + ‖s‖ := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hu' := (unit_point hm u).mpr hu
  have hv' := (unit_point hm v).mpr hv
  set p : Fin m → ℂ := fun a => (√(m : ℝ) : ℂ) * perp (point v) (point u) i a with hp
  have h1 : mean (spread (dilate (point v) s (point u))) i ≤
      ‖s‖ * ((∑ a, ‖p a‖ * ‖(1 : ℂ)‖) / m) + ‖overlap (point v) (point u) i‖ * mean v i := by
    rw [mean, mean, mul_div_assoc', mul_div_assoc', ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) hm'.le
    have e : spread (dilate (point v) s (point u)) i a = s * p a + overlap (point v) (point u) i * v i a := by
      have : (√(m : ℝ) : ℂ) * point v (i, a) = v i a := congrFun (scaled_point hm v) (i, a)
      rw [← this, hp]
      simp only [spread, scaled, dilate, NearTransversals.turn, parallelPart]; ring
    rw [e, norm_one, mul_one]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul s, norm_mul (overlap _ _ _)])
  have h2 := mean_mul_le p fun _ => 1
  have h3 : size p ≤ 1 := by
    refine size_le_of _ zero_le_one ?_
    have h4 : ∑ a, ‖p a‖ ^ 2 = m * Contour.energy (perp (point v) (point u) i) := by
      rw [Contour.energy, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [hp]; dsimp only
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg m)]
    rw [h4, mul_div_cancel_left₀ _ hm'.ne', hv'.perp_mass hu']
    nlinarith [sq_nonneg ‖overlap (point v) (point u) i‖]
  rw [size_one hm, mul_one] at h2
  have h5 := overlap_mean hm hu hv hρ hd i
  have h6 := mean_le_one hm hv i
  have h7 := mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg s)
  have h8 := mul_le_mul_of_nonneg_left h6 (norm_nonneg (overlap (point v) (point u) i))
  linarith

/-- The test on the circle of radius `r`. -/
theorem test_dilate_mean (hm : 0 < m) (hu : Unit u) (hv : Unit v) {ρ r : ℝ} (hρ : 0 ≤ ρ) (hd : 2 * deficit v ≤ ρ ^ 2) {s : ℂ}
    (hs : ‖s‖ = r) : ‖test (dilate (point v) s (point u))‖ ≤ (∏ i, (mean u i + ρ + r)) ^ m := by
  refine (test_mean hm _).trans (pow_le_pow_left₀ (prod_nonneg fun i _ => mean_nonneg _ i) ?_ m)
  exact prod_le_prod₀ (fun i _ => mean_nonneg _ i) fun i _ => hs ▸ mean_dilate hm hu hv hρ hd s i

end

end Duplex.Localize
