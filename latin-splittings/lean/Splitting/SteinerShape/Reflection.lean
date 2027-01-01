module

/- Adapted from ProperPlex/SteinerArithmetic/Reflection.lean of the library ProperPlex. -/

public import Splitting.SteinerShape.Good
public import Splitting.SteinerShape.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a modular block equation to a complex reflection estimate -/

@[expose] public section

noncomputable section

namespace Splitting.SteinerShape

open scoped ComplexConjugate
open Finset ProperPlex

theorem pair_reflect {z u w : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖(u + w) - conj z * conj (u + w)‖ ≤ 2 * ‖z * (u * w) - 1‖ := by
  have he : u + w = conj z * conj (u + w) * (z * (u * w)) := by
    calc
      _ = (z * conj z) * ((w * conj w) * u + (u * conj u) * w) := by
        rw [mul_conj_unit hz, mul_conj_unit hu, mul_conj_unit hw]
        simp
      _ = _ := by rw [map_add]; ring
  calc
    _ = ‖conj z * conj (u + w) * (z * (u * w) - 1)‖ := by
      rw [mul_sub, mul_one, ← he]
    _ ≤ _ := by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, hz, one_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [hu, hw, one_add_one_eq_two] using norm_add_le u w) (norm_nonneg _)

/-- Removing one point from the reflected sum costs at most two. -/
theorem align {z : ℂ} (hz : ‖z‖ = 1) (S : ℂ) :
    ‖z * S - conj S‖ ≤ 2 + ‖defect S z‖ := by
  have he : z * S - conj S = (z ^ 2 - conj z) + z * defect S z := by
    calc
      _ = z * S - (z * conj z) * conj S + (z * conj z) * conj z - conj z := by
        rw [mul_conj_unit hz]
        ring
      _ = _ := by unfold defect; ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := norm_sub_le (z ^ 2) (conj z)
    rw [norm_pow, Complex.norm_conj, hz] at h
    norm_num at h
    exact h
  · rw [norm_mul, hz, one_mul]

variable {n K : ℕ} {B : System n}

theorem split_defect (hB : IsSteiner B) (Z : Fin n → ℂ) (v : Fin n) :
    defect (∑ u, Z u) (Z v) = ∑ e ∈ star (steiner B) v,
      ((∑ u ∈ (steiner B e).erase v, Z u) -
        conj (Z v) * conj (∑ u ∈ (steiner B e).erase v, Z u)) := by
  have he : (∑ e ∈ star (steiner B) v, ∑ u ∈ (steiner B e).erase v, Z u) =
      (∑ u, Z u) - Z v := by
    rw [sum_partners hB, eq_sub_iff_add_eq, sum_erase_add _ _ (mem_univ v)]
  rw [sum_sub_distrib, ← mul_sum, ← map_sum, he, map_sub, defect]

namespace Data

variable (d : Data B K)

/-- Unit vectors for the phases in the input. -/
def z (v : Fin n) : ℂ := turn (d.φ v)

@[simp] theorem z_norm (v : Fin n) : ‖d.z v‖ = 1 := turn_norm _

theorem product_eq {e : ↥B} {v u w : Fin n}
    (he : e ∈ star (steiner B) v) (huw : u ≠ w)
    (hp : (steiner B e).erase v = {u, w}) (t : ℕ) :
    d.z v ^ t * (d.z u ^ t * d.z w ^ t) = turn ((t : ℝ) * (d.j e / (q n : ℝ))) := by
  obtain ⟨k, hk⟩ := d.hmod e
  unfold z
  rw [← mul_pow, ← mul_pow, ← turn_add, ← turn_add, ← cell_of_partners d.φ he huw hp, hk,
    turn_add, turn_int, mul_one, turn_nat]

theorem product_bound {e : ↥B} {v u w : Fin n}
    (he : e ∈ star (steiner B) v) (huw : u ≠ w)
    (hp : (steiner B e).erase v = {u, w}) (t : ℕ) :
    ‖d.z v ^ t * (d.z u ^ t * d.z w ^ t) - 1‖ ≤
      8 * (t : ℝ) / q n * (d.j e).natAbs := by
  rw [d.product_eq he huw hp]
  refine (turn_upper _).trans_eq ?_
  rw [abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ t by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ q n by positivity),
    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  ring

/-- Summing the pair errors over a star is a weighted error bound
for the reflection of the t-th powers. -/
theorem star_error (t : ℕ) (v : Fin n) :
    ‖defect (moment d.z t) (d.z v ^ t)‖ ≤ 16 * (t : ℝ) / q n * d.mass v := by
  unfold moment
  rw [split_defect d.hB (fun u => d.z u ^ t) v]
  unfold mass starSum
  rw [Nat.cast_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
  obtain ⟨u, w, huw, hp⟩ := partners d.hB he
  rw [hp, sum_pair huw]
  have hunit (a : Fin n) : ‖d.z a ^ t‖ = 1 := by rw [norm_pow, d.z_norm, one_pow]
  exact (pair_reflect (hunit v) (hunit u) (hunit w)).trans
    ((mul_le_mul_of_nonneg_left (d.product_bound he huw hp t) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (by ring))

end Data

end Splitting.SteinerShape

end
