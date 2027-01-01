module

/- Adapted from ProperPlex/SteinerArithmetic/Exact.lean of the library ProperPlex. -/

public import Splitting.SteinerShape.Good
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact equations on every good star -/

@[expose] public section

namespace Splitting.SteinerShape

open Finset ProperPlex

/-- At these scales the difference of the two small errors is a multiple
of one eighteenth and has to vanish. -/
theorem exact_round {A k : ℤ} {X Y : ℝ} (h : (A : ℝ) / 18 + X = Y + k)
    (hx : |X| ≤ 3 / 1000) (hy : |Y| ≤ 1 / 100) : A = 18 * k ∧ X = Y := by
  rw [abs_le] at hx hy
  have hl : (-1 : ℝ) < (A : ℝ) - 18 * (k : ℝ) := by linarith
  have hu : (A : ℝ) - 18 * (k : ℝ) < 1 := by linarith
  have hl' : -1 < A - 18 * k := by exact_mod_cast hl
  have hu' : A - 18 * k < 1 := by exact_mod_cast hu
  have ha : A = 18 * k := by omega
  rw [ha] at h
  push_cast at h
  exact ⟨ha, by linarith⟩

namespace Rounding

variable {n K : ℕ} {B : System n} {d : Data B K} (r : Rounding d)

theorem block_exact {v : Fin n} (hv : d.Good v) {e : ↥B} (he : e ∈ star (steiner B) v) :
    cellSum (steiner B) r.res e = 0 ∧
    cellSum (steiner B) r.ξ e = (d.j e : ℝ) / (q n : ℝ) := by
  obtain ⟨k, hk⟩ := d.hmod e
  have hq : (0 : ℝ) < q n := by exact_mod_cast d.q_pos
  have hbound : 100 * (d.j e).natAbs ≤ q n := by
    have := (d.weight_le_mass he).trans hv
    have := d.q_bound
    omega
  have hy : |(d.j e : ℝ) / (q n : ℝ)| ≤ 1 / 100 := by
    rw [abs_div, abs_of_pos hq, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
      div_le_div_iff₀ hq (by norm_num : (0 : ℝ) < 100), one_mul, mul_comm]
    exact_mod_cast hbound
  have hx : |cellSum (steiner B) r.ξ e| ≤ 3 / 1000 := by
    calc
      _ ≤ ∑ v ∈ steiner B e, |r.ξ v| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ steiner B e, (1 / 1000 : ℝ) := sum_le_sum (fun v _ => r.small v)
      _ = _ := by rw [sum_const, triples.steiner_card d.hB e, nsmul_eq_mul]; norm_num
  have heq : ((cellSum (steiner B) r.a e : ℤ) : ℝ) / 18 + cellSum (steiner B) r.ξ e =
      (d.j e : ℝ) / (q n : ℝ) + k := by
    rw [← hk]
    unfold cellSum
    rw [Int.cast_sum, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => (r.heq v).symm
  obtain ⟨ha, hreal⟩ := exact_round heq hx hy
  refine ⟨?_, hreal⟩
  unfold cellSum res
  rw [← Int.cast_sum]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 18).mpr
  exact ⟨k, ha⟩

theorem error_star {v : Fin n} (hv : d.Good v) :
    (q n : ℝ) * r.ξ v + (∑ u, r.ξ u) = (d.J : ℝ) / (q n : ℝ) := by
  rw [← nsmul_eq_mul, ← d.star_cell, ← d.hstar v]
  unfold starSum
  rw [Int.cast_sum, sum_div]
  exact sum_congr rfl fun e he => (r.block_exact hv he).2

/-- The good points of the common block give the sum of all the small
errors, even at points which do not themselves have a good star. -/
theorem error_sum : (∑ u, r.ξ u) = (d.J : ℝ) / (q n : ℝ) := by
  obtain ⟨e, he, hgood⟩ := d.clean
  have hne : (steiner B e).Nonempty :=
    card_pos.mp (by rw [triples.steiner_card d.hB e]; decide)
  obtain ⟨v, hv⟩ := hne
  have hzero : (∑ u ∈ steiner B e, r.ξ u) = 0 := by
    have ht := (r.block_exact (hgood v hv) (mem_star.mpr hv)).2
    simpa [he, cellSum] using ht
  have hsum : (∑ v ∈ steiner B e, ((q n : ℝ) * r.ξ v + ∑ u, r.ξ u)) =
      ∑ _v ∈ steiner B e, ((d.J : ℝ) / (q n : ℝ)) :=
    sum_congr rfl fun u hu => r.error_star (hgood u hu)
  rw [sum_add_distrib, ← mul_sum, hzero, mul_zero, zero_add, sum_const, sum_const,
    triples.steiner_card d.hB e, nsmul_eq_mul, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

end Rounding

end Splitting.SteinerShape
