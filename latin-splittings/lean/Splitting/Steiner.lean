module

public import Splitting.Spread
public import Splitting.SteinerShape.Uniform
public import Splitting.SteinerShape.Exact

@[expose] public section

/-! # Relations of a Steiner system are additive up to few blocks -/

noncomputable section

namespace Splitting
open Finset ProperPlex Selection Probabilities SteinerShape

theorem mem_clear {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {A : E → Finset V}
    {X : Finset V} {x : V} {e : E} :
    e ∈ clear A X x ↔ e ∈ star A x ∧ ∀ v ∈ A e, v ∈ X → v = x := by
  simp only [clear, mem_filter]

section Shape
variable {n K : ℕ} {B : System n} {d : Data B K}

/-- On a block of small weight the error part carries the whole weight. -/
theorem SteinerShape.Rounding.cell_exact (r : Rounding d) {e : ↥B}
    (he : 100 * (d.j e).natAbs ≤ SteinerShape.q n) :
    cellSum (steiner B) r.ξ e = (d.j e : ℝ) / (SteinerShape.q n : ℝ) := by
  obtain ⟨k, hk⟩ := d.hmod e
  have hq : (0 : ℝ) < SteinerShape.q n := by exact_mod_cast d.q_pos
  have hy : |(d.j e : ℝ) / (SteinerShape.q n : ℝ)| ≤ 1 / 100 := by
    rw [abs_div, abs_of_pos hq, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
      div_le_div_iff₀ hq (by norm_num : (0 : ℝ) < 100), one_mul, mul_comm]
    exact_mod_cast he
  have hx : |cellSum (steiner B) r.ξ e| ≤ 3 / 1000 := by
    calc
      _ ≤ ∑ v ∈ steiner B e, |r.ξ v| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ steiner B e, (1 / 1000 : ℝ) := sum_le_sum (fun v _ => r.small v)
      _ = _ := by rw [sum_const, triples.steiner_card d.hB e, nsmul_eq_mul]; norm_num
  have heq : ((cellSum (steiner B) r.a e : ℤ) : ℝ) / 18 + cellSum (steiner B) r.ξ e =
      (d.j e : ℝ) / (SteinerShape.q n : ℝ) + k := by
    rw [← hk]
    unfold cellSum
    rw [Int.cast_sum, sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => (r.heq v).symm
  exact (exact_round heq hx hy).2

/-- Points with a light star carry no error. -/
theorem SteinerShape.Rounding.good_zero (r : Rounding d) {v : Fin n} (hv : d.Good v) :
    r.ξ v = 0 := by
  have h₁ := r.error_star hv
  rw [r.error_sum] at h₁
  have hq : (0 : ℝ) < SteinerShape.q n := by exact_mod_cast d.q_pos
  exact (mul_eq_zero.mp (by linarith)).resolve_left hq.ne'

open Classical in
theorem SteinerShape.Data.few_heavy (d : Data B K) :
    100 * (univ.filter fun v => ¬ d.Good v).card ≤ 3 * n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < K from d.hK)
  calc
    _ = ∑ _v with ¬ d.Good _v, 100 * K := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ ∑ v with ¬ d.Good v, d.mass v :=
      sum_le_sum fun v hv => (lt_of_not_ge (mem_filter.mp hv).2).le
    _ ≤ ∑ v, d.mass v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ ≤ _ := by rw [mul_assoc]; exact d.mass_total

end Shape

/-- The one-sided inequality for every Steiner system. -/
theorem steiner_core : SteinerCore := by
  classical
  refine ⟨0, fun n r hs _ B hB X G hc hG θ δ P j J hl hR hz => ?_⟩
  have hn9 : 9 ≤ n := (show 9 ≤ 1000 by norm_num).trans (hs.large.trans hs.r_le)
  have hg := steiner_geometry hB hn9
  have hp := Nat.pow_pos (n := 50) hs.r_pos
  have hr := hs.large
  have hnr : 1000 ≤ n := hr.trans hs.r_le
  have hq0 : 0 < (n - 1) / 2 - 1 := by omega
  let d : Data B (8 * r ^ 50) := ⟨hB, by omega, hs.arithmetic_steiner,
    θ - offset (steiner B) ((n - 1) / 2 - 1) δ P, J, j,
    fun e => hR.adjusted hg.three hq0 hl e, hR.same, hR.small⟩
  obtain ⟨ρ⟩ := d.rounding_exists
  have hqR : (0 : ℝ) < (((n - 1) / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hq0
  let Ξ : Finset ↥B := univ.filter fun e => (n - 1) / 2 - 1 < 100 * (j e).natAbs
  refine near_additive hs hg hc hG
    (β₀ := fun v => (((n - 1) / 2 - 1 : ℕ) : ℝ) * ρ.ξ v) ?_ ?_ Ξ ?_ ?_
  · intro v hv
    let N := univ.filter fun u => ¬ d.Good u
    have h₁ := hc.outside v hv
    have h₂ := crossed_card hg N v
    have h₃ := d.few_heavy
    have h₄ := hg.reg v
    have h₅ : (star (steiner B) v \ G).card * 1000 ≤ 2 * n :=
      (Nat.mul_le_mul_left _ (hr.trans (Nat.le_self_pow (by decide) r))).trans h₁
    have hex : ∃ e ∈ star (steiner B) v, e ∈ G ∧ e ∈ clear (steiner B) N v := by
      by_contra! hbad
      have hsub : star (steiner B) v ⊆
          (star (steiner B) v \ G) ∪ (star (steiner B) v \ clear (steiner B) N v) := by
        intro e he
        by_cases h : e ∈ G
        · exact mem_union_right _ (mem_sdiff.mpr ⟨he, hbad e he h⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨he, h⟩)
      have h₆ := (card_le_card hsub).trans (card_union_le _ _)
      rw [h₄] at h₆
      change _ ≤ N.card at h₂
      change 100 * N.card ≤ _ at h₃
      omega
    obtain ⟨e, he, heG, hcl⟩ := hex
    have hsum : cellSum (steiner B) ρ.ξ e = 0 := by
      rw [ρ.cell_exact (by change 100 * (j e).natAbs ≤ _; rw [hz e heG]; simp)]
      change ((j e : ℤ) : ℝ) / _ = 0
      rw [hz e heG, Int.cast_zero, zero_div]
    have hv0 : ρ.ξ v = 0 := by
      rw [← hsum, cellSum, sum_eq_single_of_mem v (mem_star.mp he)]
      intro u hu hne
      refine ρ.good_zero ?_
      by_contra hbad
      exact hne ((mem_clear.mp hcl).2 u hu (mem_filter.mpr ⟨mem_univ _, hbad⟩))
    change _ * ρ.ξ v = 0
    rw [hv0, mul_zero]
  · rw [← mul_sum, ρ.error_sum]
    change ((3 : ℕ) : ℝ) * (_ * ((J : ℝ) / (((n - 1) / 2 - 1 : ℕ) : ℝ))) = _
    rw [mul_div_cancel₀ _ hqR.ne', Nat.cast_ofNat]
  · intro e _ _ he
    have hle : 100 * (d.j e).natAbs ≤ SteinerShape.q n := by
      have : ¬ (n - 1) / 2 - 1 < 100 * (j e).natAbs := fun h =>
        he (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact not_lt.mp this
    have h := ρ.cell_exact hle
    change cellSum (steiner B) ρ.ξ e = (j e : ℝ) / (((n - 1) / 2 - 1 : ℕ) : ℝ) at h
    simp only [cellSum] at h ⊢
    rw [← mul_sum, h, mul_div_cancel₀ _ hqR.ne']
  · have h₁ : Ξ.card * ((n - 1) / 2 - 1) ≤ 100 * (n * (8 * r ^ 50)) := by
      calc
        _ = ∑ _e ∈ Ξ, ((n - 1) / 2 - 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ e ∈ Ξ, 100 * (j e).natAbs := sum_le_sum fun e he => (mem_filter.mp he).2.le
        _ ≤ ∑ e, 100 * (j e).natAbs :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
        _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hR.small
    have h₂ : Ξ.card ≤ 3200 * r ^ 50 := by
      apply Nat.le_of_mul_le_mul_right _ hs.n_pos
      calc
        _ ≤ Ξ.card * (4 * ((n - 1) / 2 - 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * (Ξ.card * ((n - 1) / 2 - 1)) := by ring
        _ ≤ 4 * (100 * (n * (8 * r ^ 50))) := Nat.mul_le_mul_left _ h₁
        _ = _ := by ring
    have h₃ : 3200 ≤ r ^ 2 := by nlinarith
    calc
      _ ≤ 3200 * r ^ 50 * r ^ 8 := Nat.mul_le_mul_right _ h₂
      _ = 3200 * r ^ 58 := by ring
      _ ≤ r ^ 2 * r ^ 58 := Nat.mul_le_mul_right _ h₃
      _ = r ^ 60 := by ring
      _ ≤ n := hs.pow_le (by decide)

end Splitting

end
