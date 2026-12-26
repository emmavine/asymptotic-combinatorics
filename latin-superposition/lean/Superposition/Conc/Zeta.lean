module

public import Superposition.Conc.Trace

/-!
# The operator bound for tables of sum zero
-/

@[expose] public section

namespace Superposition

open Finset Equiv

variable {n : ℕ}

/-- The sum of a table along a target. -/
def lineSum (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) (u : Fin n → Fin n → ℝ) (p : Fin n × Fin n) : ℝ :=
  ∑ y, u y (tg a b U p y)

theorem lineSum_cube (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) (hn : 0 < n) {u : Fin n → Fin n → ℝ}
    (hu : ∑ y, ∑ v, u y v = 0) :
    (∑ p, lineSum a b U u p ^ 2) ^ 3 ≤ tr3 a b U * (∑ y, ∑ v, u y v ^ 2) ^ 3 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set B : Fin n × Fin n → Fin n × Fin n → ℝ := fun x p => (if tg a b U p x.1 = x.2 then 1 else 0) - 1 / n with hB
  have h := op_cube B fun x => u x.1 x.2
  have e1 : ∀ p, ∑ x, B x p * u x.1 x.2 = lineSum a b U u p := by
    intro p
    simp only [hB, sub_mul, sum_sub_distrib, Fintype.sum_prod_type]
    rw [show ∑ y, ∑ v, 1 / (n : ℝ) * u y v = 0 by simp only [← mul_sum, hu, mul_zero], sub_zero]
    unfold lineSum
    refine sum_congr rfl fun y _ => ?_
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_univ _)]
  have e2 : ∀ p q, ∑ x, B x p * B x q = (co (tg a b U p) (tg a b U q) : ℝ) - 1 := by
    intro p q
    have t : ∀ y, ∑ v, B (y, v) p * B (y, v) q =
        (if tg a b U p y = tg a b U q y then (1 : ℝ) else 0) - 1 / n := by
      intro y
      have : ∀ v, B (y, v) p * B (y, v) q =
          (if tg a b U p y = v then (if tg a b U q y = v then (1 : ℝ) else 0) else 0) -
            (if tg a b U p y = v then 1 / (n : ℝ) else 0) - (if tg a b U q y = v then 1 / (n : ℝ) else 0) +
              1 / n * (1 / n) := by
        intro v; simp only [hB]; split_ifs <;> ring
      simp only [this, sum_add_distrib, sum_sub_distrib]
      rw [sum_ite_eq, if_pos (mem_univ _), sum_ite_eq, if_pos (mem_univ _), sum_ite_eq, if_pos (mem_univ _), sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (if tg a b U q y = tg a b U p y then (1 : ℝ) else 0) =
          if tg a b U p y = tg a b U q y then (1 : ℝ) else 0 := if_congr eq_comm rfl rfl
      rw [this]; field_simp; ring
    rw [Fintype.sum_prod_type]
    simp only [t, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_boole]; unfold co; field_simp
  simp only [e1, e2] at h
  have s2 : ∑ x : Fin n × Fin n, u x.1 x.2 ^ 2 = ∑ y, ∑ v, u y v ^ 2 := Fintype.sum_prod_type _
  rw [s2] at h
  exact h

theorem tr3_nonneg (a b : Fin n → Perm (Fin n)) (U : Perm (Fin n)) : 0 ≤ tr3 a b U := by
  rcases Nat.lt_or_ge n 2 with h | h
  · -- orders 0 and 1
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · unfold tr3; simp
    · obtain rfl : n = 1 := by omega
      have : ∀ P Q : Perm (Fin 1), (co P Q : ℝ) - 1 = 0 := fun P Q => by
        rw [Subsingleton.elim P Q, co_self]; norm_num
      unfold tr3; simp only [this]; simp
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have ij : i ≠ j := fun e => absurd (Fin.ext_iff.1 e) (by simp [i, j])
  set u : Fin n → Fin n → ℝ := fun y v => if y = i then (if v = i then 1 else if v = j then -1 else 0) else 0 with hu
  have s0 : ∑ y, ∑ v, u y v = 0 := by
    have : ∀ y, ∑ v, u y v = 0 := by
      intro y
      simp only [hu]
      split_ifs
      · have : ∀ v, (if v = i then (1 : ℝ) else if v = j then -1 else 0) =
            (if v = i then 1 else 0) + if v = j then -1 else 0 := by
          intro v
          by_cases h1 : v = i
          · subst h1; simp [ij]
          · simp [h1]
        simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; norm_num
      · simp
    simp [this]
  have pos : 0 < ∑ y, ∑ v, u y v ^ 2 := by
    refine lt_of_lt_of_le one_pos ?_
    refine le_trans ?_ (single_le_sum (fun y _ => sum_nonneg fun v _ => sq_nonneg (u y v)) (mem_univ i))
    refine le_trans ?_ (single_le_sum (fun v _ => sq_nonneg (u i v)) (mem_univ i))
    simp [hu]
  have h := lineSum_cube a b U (by omega) s0
  have l : 0 ≤ (∑ p, lineSum a b U u p ^ 2) ^ 3 := pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) 3
  exact nonneg_of_mul_nonneg_left (l.trans h) (by positivity)

theorem lineSum_trivial {a b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (U : Perm (Fin n))
    (u : Fin n → Fin n → ℝ) : ∑ p, lineSum a b U u p ^ 2 ≤ (n : ℝ) ^ 2 * ∑ y, ∑ v, u y v ^ 2 := by
  have h1 : ∀ p, lineSum a b U u p ^ 2 ≤ n * ∑ y, u y (tg a b U p y) ^ 2 := by
    intro p
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun y => u y (tg a b U p y))
    rwa [card_univ, Fintype.card_fin] at this
  refine (sum_le_sum fun p _ => h1 p).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  have h2 : ∀ y, ∑ p, u y (tg a b U p y) ^ 2 = n * ∑ v, u y v ^ 2 := by
    intro y
    rw [mul_sum, ← sum_fiberwise (univ : Finset (Fin n × Fin n)) (fun p => tg a b U p y)]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, nsmul_eq_mul]
    congr 1
    have := tg_fibre hb a U y v
    refine (congrArg (Nat.cast : ℕ → ℝ) ?_).trans (congrArg (Nat.cast : ℕ → ℝ) this)
    congr 1; ext p; simp only [mem_filter, mem_univ, true_and]; exact eq_comm
  simp only [h2, ← mul_sum]; ring

/-- **The operator bound.** -/
theorem lineSum_le {a b : Fin n → Perm (Fin n)} (hb : LatinSeq.IsLatinSquare b) (U : Perm (Fin n)) (hn : 0 < n)
    {u : Fin n → Fin n → ℝ} (hu : ∑ y, ∑ v, u y v = 0) {s : ℝ} (hs : 0 ≤ s) :
    ∑ p, lineSum a b U u p ^ 2 ≤ (s + (n : ℝ) ^ 2 * if s ^ 3 < tr3 a b U then 1 else 0) * ∑ y, ∑ v, u y v ^ 2 := by
  have p0 : 0 ≤ ∑ y, ∑ v, u y v ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  split_ifs with h
  · refine (lineSum_trivial hb U u).trans (mul_le_mul_of_nonneg_right ?_ p0); linarith
  · rw [mul_zero, add_zero]
    have c := lineSum_cube a b U hn hu
    have : (∑ p, lineSum a b U u p ^ 2) ^ 3 ≤ (s * ∑ y, ∑ v, u y v ^ 2) ^ 3 := by
      rw [mul_pow]; exact c.trans (mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity))
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hs p0) this

end Superposition
