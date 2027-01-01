module

/- Adapted from ProperPlex/SteinerArithmetic/Good.lean of the library ProperPlex. -/

public import Splitting.SteinerShape.Design
import Mathlib.Tactic.Ring

/-! # Good points and a common block of weight zero -/

@[expose] public section

namespace Splitting.SteinerShape.Data

open Finset ProperPlex

variable {n K : ℕ} {B : System n} (d : Data B K)

theorem mass_total : (∑ v, d.mass v) ≤ 3 * (n * K) := by
  unfold mass
  rw [(triples.steiner_card d.hB).sum_stars, smul_eq_mul]
  exact Nat.mul_le_mul_left 3 d.hs

theorem mass_le (v : Fin n) : d.mass v ≤ n * K := by
  unfold mass starSum
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)) d.hs

theorem weight_le_mass {e : ↥B} {v : Fin n} (he : e ∈ star (steiner B) v) :
    (d.j e).natAbs ≤ d.mass v :=
  single_le_sum (f := fun e => (d.j e).natAbs) (fun _ _ => Nat.zero_le _) he

/-- A set of more than one twenty-fourth of the points contains a good point. -/
theorem good_in (s : Finset (Fin n)) (hs : n < 24 * s.card) : ∃ v ∈ s, d.Good v := by
  by_contra! h
  have hc : 100 * s.card * K ≤ 3 * n * K := by
    calc
      _ = ∑ _v ∈ s, 100 * K := by simp; ring
      _ ≤ ∑ v ∈ s, d.mass v := by
        refine sum_le_sum fun v hv => ?_
        exact (lt_of_not_ge (h v hv)).le
      _ ≤ ∑ v, d.mass v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := by rw [mul_assoc]; exact d.mass_total
  have := Nat.le_of_mul_le_mul_right hc d.hK
  omega

/-- Charge each block for its three star masses and for its own weight. -/
def cost (e : ↥B) : ℕ := cellSum (steiner B) d.mass e + 100 * K * (d.j e).natAbs

theorem cost_total : (∑ e, d.cost e) ≤ Fintype.card (↥B) * (10 * K) := by
  unfold cost
  rw [sum_add_distrib, d.hB.regular.full.sum_letters, smul_eq_mul, ← mul_sum]
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ d.mass_total) (Nat.mul_le_mul_left _ d.hs))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
  calc
    _ = (9 * rho n + 300 * K) * (n * K) := by ring
    _ ≤ (9 * rho n + rho n) * (n * K) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left d.rho_bound _)
    _ = (rho n * n) * (10 * K) := by ring
    _ = _ := by rw [← d.size]; ring

/-- A single low-cost block works both for phase alignment and for summing
the exact relations at its three points. -/
theorem clean : ∃ e : ↥B, d.j e = 0 ∧ ∀ v ∈ steiner B e, d.Good v := by
  have hK := d.hK
  have hp : 0 < rho n * n := Nat.mul_pos
    (by have := d.rho_bound; omega) (by have := d.order; omega)
  rw [← d.size] at hp
  have hne : (univ : Finset (↥B)).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  have he : ∃ e, d.cost e ≤ 10 * K := by
    by_contra! h
    have hl := sum_lt_sum_of_nonempty hne (fun e _ => h e)
    rw [sum_const, smul_eq_mul, card_univ] at hl
    exact (not_lt.mpr d.cost_total) hl
  obtain ⟨e, he⟩ := he
  unfold cost at he
  refine ⟨e, ?_, ?_⟩
  · by_contra hj
    have ht := Nat.le_mul_of_pos_right (100 * K) (by omega : 0 < (d.j e).natAbs)
    omega
  · intro v hv
    have hm : d.mass v ≤ cellSum (steiner B) d.mass e :=
      single_le_sum (f := d.mass) (fun _ _ => Nat.zero_le _) hv
    unfold Good
    omega

end Splitting.SteinerShape.Data
