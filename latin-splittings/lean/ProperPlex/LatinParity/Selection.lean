module

public import ProperPlex.LatinParity.Stars
import Mathlib.Tactic.Ring

/-! # Finding a cell with two good neighbours -/

@[expose] public section

namespace ProperPlex.LatinParity.Data

open Finset

variable {E : Type} [Fintype E] {n K : ℕ} [NeZero n] (d : Data E n K)

/-- A letter is good if the total absolute weight in its star is small. -/
def Good (i : Fin 3) (v : Fin n) : Prop := d.mass i v ≤ 4 * K

theorem good_exists (i : Fin 3) : ∃ v, d.Good i v := by
  obtain ⟨v, h⟩ := d.light i
  exact ⟨v, h.trans (by omega)⟩

include d in
theorem quadratic_bound : 8 * (4 * K) * (4 * K) < n := by
  let L := 4 * K
  have hK := d.hK
  have hL : 1 ≤ L := by unfold L; omega
  calc
    _ = 1 * (8 * L * L) := by rw [one_mul]
    _ ≤ L * (8 * L * L) := Nat.mul_le_mul_right _ hL
    _ = (2 * L) ^ 3 := by ring
    _ < n := d.wide

/-- Weighting the cell more heavily when its centre is good guarantees
an exact zero weight in that case. In all cases both neighbours are good. -/
theorem pick {i b c : Fin 3} (h : Triple i b c) (v : Fin n) :
    ∃ e ∈ line d.p i v, d.Good b (d.p b e) ∧ d.Good c (d.p c e) ∧
      (d.j e).natAbs ≤ 4 * K ∧ (d.Good i v → d.j e = 0) := by
  let L := 4 * K
  let a := if d.mass i v ≤ L then L else 1
  let cost (e : E) := d.mass b (d.p b e) + d.mass c (d.p c e) + a * (d.j e).natAbs
  have hK := d.hK
  have hw : a * d.mass i v ≤ n * K := by
    unfold a
    split
    next h =>
      have hq : 8 * (L * L) < n := by rw [← mul_assoc]; exact d.quadratic_bound
      calc
        _ ≤ L * L := Nat.mul_le_mul_left _ h
        _ ≤ n := by omega
        _ ≤ n * K := Nat.le_mul_of_pos_right _ hK
    next =>
      rw [one_mul]
      exact (single_le_sum (f := d.mass i) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans
        (d.sum_mass i)
  have hc : (∑ e ∈ line d.p i v, cost e) ≤ (line d.p i v).card * (3 * K) := by
    unfold cost
    rw [sum_add_distrib, sum_add_distrib, sum_project d.p d.hp h.ib,
      sum_project d.p d.hp h.ic, ← mul_sum, d.card_line]
    change (∑ u, d.mass b u) + (∑ u, d.mass c u) + a * d.mass i v ≤ n * (3 * K)
    have hb := d.sum_mass b
    have hc := d.sum_mass c
    rw [show n * (3 * K) = 3 * (n * K) by ring]
    omega
  have hn : (line d.p i v).Nonempty := card_pos.mp (by rw [d.card_line]; exact NeZero.pos n)
  obtain ⟨e, he, hc⟩ := exists_low hn cost hc
  unfold cost at hc
  have ha : 1 ≤ a := by unfold a L; split <;> omega
  have hj := Nat.le_mul_of_pos_left (d.j e).natAbs ha
  refine ⟨e, he, ?_, ?_, by omega, ?_⟩
  · unfold Good
    omega
  · unfold Good
    omega
  · intro hv
    have heq : a = 4 * K := if_pos hv
    by_contra hne
    have hpos : 1 ≤ (d.j e).natAbs := by omega
    have := Nat.le_mul_of_pos_right a hpos
    omega

end ProperPlex.LatinParity.Data
