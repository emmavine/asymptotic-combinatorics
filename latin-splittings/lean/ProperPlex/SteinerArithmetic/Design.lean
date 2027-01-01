module

public import ProperPlex.SteinerArithmetic.Statement

/-! # The pairs on a star partition all points other than its centre -/

@[expose] public section

namespace ProperPlex.SteinerArithmetic

open Finset

variable {n K : ℕ} {B : System n} {R : Type} [AddCommMonoid R]

theorem partners (hB : IsSteiner B) {v : Fin n} {e : ↥B}
    (he : e ∈ star (steiner B) v) :
    ∃ u w, u ≠ w ∧ (steiner B e).erase v = {u, w} := by
  apply card_eq_two.mp
  rw [card_erase_of_mem (mem_star.mp he), triples.steiner_card hB e]

theorem cell_of_partners (f : Fin n → R) {v u w : Fin n} {e : ↥B}
    (he : e ∈ star (steiner B) v) (huw : u ≠ w)
    (hp : (steiner B e).erase v = {u, w}) :
    cellSum (steiner B) f e = f v + (f u + f w) := by
  unfold cellSum
  rw [← add_sum_erase _ _ (mem_star.mp he), hp]
  simp [huw]

theorem sum_partners (hB : IsSteiner B) (v : Fin n) (f : Fin n → R) :
    (∑ e ∈ star (steiner B) v, ∑ u ∈ (steiner B e).erase v, f u) =
      ∑ u ∈ univ.erase v, f u := by
  rw [swap_incidence (fun e => (steiner B e).erase v) _ (fun _ u => f u)]
  have he : univ.erase v = univ.filter (fun u => u ≠ v) := by ext; simp
  rw [he, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u = v
  · subst u
    simp
  · simp only [mem_erase, hu, ne_eq, not_false_eq_true, true_and, if_false, if_true]
    rw [sum_const, hB.pair v u (Ne.symm hu), one_smul]

theorem star_degree (hB : IsSteiner B) (v : Fin n) : rho n * 2 = n - 1 := by
  have he := sum_partners hB v (fun _ => (1 : ℕ))
  have hs : ∀ e ∈ star (steiner B) v, (∑ _u ∈ (steiner B e).erase v, (1 : ℕ)) = 2 := by
    intro e he
    rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_star.mp he),
      triples.steiner_card hB e]
  rw [sum_const_nat hs, hB.regular v, sum_const, smul_eq_mul, mul_one, card_erase_of_mem
    (mem_univ _), card_univ, Fintype.card_fin] at he
  exact he

/-- Summing all block sums through one point. -/
theorem sum_at_point (hB : IsSteiner B) (hn : 3 ≤ n) (v : Fin n) (f : Fin n → R) :
    starSum (steiner B) (cellSum (steiner B) f) v =
      q n • f v + ∑ u, f u := by
  have hr : (star (steiner B) v).card = q n + 1 := by
    rw [hB.regular v]
    unfold q rho
    omega
  unfold starSum cellSum
  calc
    _ = ∑ e ∈ star (steiner B) v, (f v + ∑ u ∈ (steiner B e).erase v, f u) := by
      exact sum_congr rfl fun e he => (add_sum_erase _ f (mem_star.mp he)).symm
    _ = _ := by
      rw [sum_add_distrib, sum_const, hr, add_smul, one_smul, sum_partners hB, add_assoc,
        add_sum_erase _ _ (mem_univ v)]

namespace Data

variable (d : Data B K)

include d

theorem order : 10 ^ 12 ≤ n := by
  have := d.hn
  have := d.hK
  omega

theorem rho_bound : 300 * K ≤ rho n := by
  have := d.hn
  have := d.hK
  unfold rho
  omega

theorem q_bound : 10000 * K ≤ q n := by
  have := d.hn
  have := d.hK
  unfold q rho
  omega

theorem q_pos : 0 < q n := by
  have := d.q_bound
  have := d.hK
  omega

theorem order_le : n ≤ 3 * q n := by
  have := d.order
  unfold q rho
  omega

theorem three_dvd_q : 3 ∣ q n := by
  have := d.order
  have hr := star_degree d.hB ⟨0, by omega⟩
  have := d.h3
  unfold q
  omega

theorem size : 3 * Fintype.card (↥B) = rho n * n := by
  simpa using d.hB.regular.size (triples.steiner_card d.hB)

theorem star_cell (v : Fin n) (f : Fin n → R) :
    starSum (steiner B) (cellSum (steiner B) f) v = q n • f v + ∑ u, f u :=
  sum_at_point d.hB (by have := d.order; omega) v f

end Data

end ProperPlex.SteinerArithmetic
