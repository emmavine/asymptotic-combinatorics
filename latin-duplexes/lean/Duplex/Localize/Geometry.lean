module

public import Duplex.Localize.Disc
public import Duplex.Points.Main

@[expose] public section

/-!
# The perpendicular mass

The perpendicular mass of a point is at most its square distance to the axis modulo phases. If a point is near one axis, it has a
large perpendicular mass in every other separated direction. The test on a dilated point is controlled by this mass.
-/

namespace Duplex.Localize
open Finset Duplex.Words Duplex.Gains Duplex.Points NearTransversals NearTransversals.Contour
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {m : ℕ} {u v w : Vect m}

/-- The function of mean square one which belongs to a point. -/
def spread (z : Point m) : Vect m := fun i a => scaled z (i, a)

lemma point_spread (hm : 0 < m) (z : Point m) : point (spread z) = z := by
  funext p
  rw [point, spread, scaled, mul_div_cancel_left₀ _ (sqrt_complex_ne hm)]

lemma unit_point (hm : 0 < m) (u : Vect m) : UnitBlocks (point u) ↔ Unit u := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine forall_congr' fun i => ?_
  have : ∑ x, ‖point u (i, x)‖ ^ 2 = (∑ a, ‖u i a‖ ^ 2) / m := by
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [point, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [this, div_eq_one_iff_eq hm']

lemma unit_spread (hm : 0 < m) {z : Point m} (hz : UnitBlocks z) : Unit (spread z) := by
  rw [← unit_point hm, point_spread hm]; exact hz

/-- The mass of the perpendicular parts. -/
def rest (v z : Point m) : ℝ := ∑ i, Contour.energy (perp v z i)

lemma rest_eq {v z : Point m} (hv : UnitBlocks v) (hz : UnitBlocks z) : rest v z = ∑ i, (1 - ‖overlap v z i‖ ^ 2) :=
  sum_congr rfl fun i _ => hv.perp_mass hz i

lemma energy_sub_phase {x y : Fin m → ℂ} (hx : Contour.energy x = 1) (hy : Contour.energy y = 1) {t : ℂ} (ht : ‖t‖ = 1) :
    Contour.energy (y - t • x) = 2 - 2 * (conj t * herm x y).re := by
  have h1 : ∀ a, ‖(y - t • x) a‖ ^ 2 = ‖y a‖ ^ 2 + ‖x a‖ ^ 2 - 2 * (conj t * (conj (x a) * y a)).re := by
    intro a
    have := Complex.normSq_sub (y a) (t * x a)
    rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm, norm_mul, ht, one_mul, map_mul] at this
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this]
    congr 3
    ring
  have h2 : herm x y = ∑ a, conj (x a) * y a := rfl
  simp only [Contour.energy] at hx hy ⊢
  simp only [h1, sum_sub_distrib, sum_add_distrib, hx, hy, h2, mul_sum, Complex.re_sum]
  ring

lemma exists_phase (h : ℂ) : ∃ t : ℂ, ‖t‖ = 1 ∧ (conj t * h).re = ‖h‖ :=
  ⟨phase h, norm_phase h, by rw [conj_phase_mul, Complex.ofReal_re]⟩

lemma gapSq_blocks (z : Fin 3 → ℂ) (u v : Vect m) :
    gapSq z u v = ∑ i, Contour.energy (block (point u) i - z i • block (point v) i) := by
  rw [gapSq, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Contour.energy, sum_div]
  refine sum_congr rfl fun a _ => ?_
  have e : (block (point u) i - z i • block (point v) i) a = (u i a - z i * v i a) / (√(m : ℝ) : ℂ) := by
    simp only [Pi.sub_apply, Pi.smul_apply, block, point, smul_eq_mul]; ring
  rw [e, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg m)]

/-- The perpendicular mass is below the distance. -/
theorem rest_le (hm : 0 < m) (hu : Unit u) (hv : Unit v) {t : Fin 3 → ℂ} (ht : Phases t) :
    rest (point v) (point u) ≤ gapSq t u v := by
  have hu' := (unit_point hm u).mpr hu
  have hv' := (unit_point hm v).mpr hv
  rw [rest_eq hv' hu', gapSq_blocks]
  refine sum_le_sum fun i _ => ?_
  rw [energy_sub_phase (x := block (point v) i) (y := block (point u) i) (hv' i) (hu' i) (ht i)]
  have h1 : (conj (t i) * herm (block (point v) i) (block (point u) i)).re ≤ ‖overlap (point v) (point u) i‖ := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_mul, Complex.norm_conj, ht i, one_mul]; rfl
  nlinarith [sq_nonneg (1 - ‖overlap (point v) (point u) i‖)]

/-- **Near one axis, the other axes see a large perpendicular mass.** -/
theorem rest_ge (hm : 0 < m) (hu : Unit u) (hw : Unit w) {t : Fin 3 → ℂ} (ht : Phases t) {c : ℝ} (c0 : 0 ≤ c)
    (hn : gapSq t u v ≤ c / 16) (hc : ∀ z, Phases z → c ≤ gapSq z v w) : c / 8 ≤ rest (point w) (point u) := by
  have hu' := (unit_point hm u).mpr hu
  have hw' := (unit_point hm w).mpr hw
  choose s hs hs' using fun i => exists_phase (overlap (point w) (point u) i)
  have h1 : gapSq s u w ≤ 2 * rest (point w) (point u) := by
    rw [rest_eq hw' hu', gapSq_blocks, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [energy_sub_phase (x := block (point w) i) (y := block (point u) i) (hw' i) (hu' i) (hs i), show herm (block (point w) i) (block (point u) i) = overlap (point w) (point u) i from rfl, hs']
    have := overlap_bound hw' hu' i
    nlinarith [norm_nonneg (overlap (point w) (point u) i)]
  have h2 := hc (fun i => conj (t i) * s i) fun i => by rw [norm_mul, Complex.norm_conj, ht i, hs i, one_mul]
  have h3 : gapSq (fun i => conj (t i) * s i) v w ≤ 2 * gapSq t u v + 2 * gapSq s u w := by
    simp only [gapSq]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have e : t i * (v i a - conj (t i) * s i * w i a) = (u i a - s i * w i a) - (u i a - t i * v i a) := by
      linear_combination (-(s i * w i a)) * unit_mul_conj (ht i)
    have n : ‖v i a - conj (t i) * s i * w i a‖ = ‖(u i a - s i * w i a) - (u i a - t i * v i a)‖ := by
      rw [← e, norm_mul, ht i, one_mul]
    rw [n]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u i a - s i * w i a) (u i a - t i * v i a)) 2
    nlinarith [sq_nonneg (‖u i a - s i * w i a‖ - ‖u i a - t i * v i a‖)]
  linarith

/-- The test on a dilated point. -/
theorem test_dilate_le {v z : Point m} (hv : UnitBlocks v) (hz : UnitBlocks z) {s : ℂ} {R : ℝ} (hs : ‖s‖ = R) :
    ‖test (dilate v s z)‖ ≤ Real.exp (m * ((R ^ 2 - 1) * rest v z) / 2) := by
  rw [test_blocks, norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => blockTest_bound _).trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  rw [rest, mul_sum, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have h := energy_orth_scaled (hv.orth z i) s 1
  rw [one_smul, norm_one, one_pow, one_mul, hv.parallel_mass, hs] at h
  rw [dilate, turn_block, h, hv.perp_mass hz]
  ring

lemma test_unit {z : Point m} (hz : UnitBlocks z) : ‖test z‖ ≤ 1 := by
  rw [test_blocks, norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => blockTest_unit (hz i)

end

end Duplex.Localize
