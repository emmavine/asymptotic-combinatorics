module

public import ProperPlex.LatinParity.Reflection
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! # Small integer lifts of concentrated labels -/

@[expose] public section

namespace ProperPlex.LatinParity

open Finset

/-- Equality in the cyclic group is exact for these three small values. -/
theorem small_pair {n L : ℕ} (a b c : ℤ) (hn : 4 * L < n)
    (ha : a.natAbs ≤ L) (hb : b.natAbs ≤ L) (hc : c.natAbs ≤ L)
    (he : (a : ZMod n) + b = c) : a + b = c := by
  rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have ht : (c - (a + b)).natAbs < (n : ℤ).natAbs := by omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he ht
  omega

namespace Data

variable {E : Type} [Fintype E] {n K : ℕ} [NeZero n] (d : Data E n K)
variable {N : ℕ} {C : Fin 3 → ZMod n}

/-- Read off a small lift from one cell with good neighbours. -/
theorem lift_one (hz : (∑ i, C i) = 0)
    (hconst : ∀ i v, d.Good i v → (N : ZMod n) * d.ψ i v = C i)
    (i : Fin 3) (v : Fin n) :
    ∃ r : ℤ, r.natAbs ≤ N * (4 * K) ∧ (d.Good i v → r = 0) ∧
      (r : ZMod n) = (N : ZMod n) * d.ψ i v - C i := by
  obtain ⟨b, c, h⟩ := triple_from i
  obtain ⟨e, he, hb, hc, hsmall, hzero⟩ := d.pick h v
  refine ⟨(N : ℤ) * d.j e, ?_, ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left N hsmall
  · intro hv
    rw [hzero hv, mul_zero]
  · rw [h.total] at hz
    rw [Int.cast_mul, Int.cast_natCast, ← d.label h e, mem_line.mp he, mul_add, mul_add,
      hconst b _ hb, hconst c _ hc]
    calc
      _ = (N : ZMod n) * d.ψ i v - C i + (C i + C b + C c) := by ring
      _ = _ := by rw [hz, add_zero]

/-- On every good star, all the other letters' lifts add up in the integers.
No exceptional cells need to be removed. -/
theorem lifted_stars (a : Fin 3) (x : ZMod n) (hx : n < 4 * K * d.mult a x) :
    ∃ N : ℕ, Odd N ∧ ∃ R : Fin 3 → ℤ, ∀ {i b c}, Triple i b c →
      R b + R c = (N : ℤ) * d.J := by
  obtain ⟨N, ho, hs, C, hz, hconst⟩ := d.constants a x hx
  choose r hr using d.lift_one hz hconst
  have hn : 4 * (N * (4 * K)) < n := by
    calc
      _ ≤ 4 * (2 * (4 * K) * (4 * K)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
      _ = 8 * (4 * K) * (4 * K) := by ring
      _ < n := d.quadratic_bound
  refine ⟨N, ho, (fun i => ∑ v, r i v), ?_⟩
  intro i b c h
  obtain ⟨v, hv⟩ := d.good_exists i
  change (∑ u, r b u) + (∑ u, r c u) = (N : ℤ) * d.J
  rw [← sum_project d.p d.hp h.ib v (r b), ← sum_project d.p d.hp h.ic v (r c),
    ← sum_add_distrib,
    ← d.sum_line i v, mul_sum]
  refine sum_congr rfl (fun e he => ?_)
  apply small_pair _ _ _ hn (hr b _).1 (hr c _).1
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ ((d.weight_le_mass he).trans hv)
  · have hsum : C i + C b + C c = 0 := (h.total C).symm.trans hz
    rw [(hr b _).2.2, (hr c _).2.2, Int.cast_mul, Int.cast_natCast, ← d.label h e,
      mem_line.mp he, mul_add, mul_add, hconst i v hv]
    calc
      _ = C i + (N : ZMod n) * d.ψ b (d.p b e) + (N : ZMod n) * d.ψ c (d.p c e)
          - (C i + C b + C c) := by ring
      _ = _ := by rw [hsum, sub_zero]

end Data

end ProperPlex.LatinParity
