module

public import SpectralFactors.Nibble.Calendars
public import SpectralFactors.Nibble.Budget

@[expose] public section

/-! A potential for summing over all possible terminal matchings. -/

namespace SpectralFactors.Nibble

open Finset Real
open scoped Classical

noncomputable section

variable {C B L : Type} [Fintype C] [Fintype B] [Fintype L] {d D : ℕ} {a z : ℝ}

namespace Frame

variable (A : Frame C B L d D)

lemma terminal (q : Scale d D a) (hz : a ≤ z) (ht : z ≤ 2 * a)
    {P : Finset B} (h : A.Ready a z P) :
    exp (-((2 + 20 * a) * A.m * z)) ≤ A.mass a z P := by
  have ha := q.pos
  have hp := q.pos.trans_le hz
  have hm := A.m_nonneg
  have hs := q.terminal_scale hz ht
  have hu := (A.vacant_upper q hz h).trans (mul_le_mul_of_nonneg_right hs hm)
  have hl (l : L) : (((A.vacant P) ∩ A.line l).card : ℝ) ≤ 3 * a * d := by
    refine (A.line_upper q hz h.2 l).trans ?_
    exact mul_le_mul hs (by exact_mod_cast A.upper l) (by positivity) (by positivity)
  have hP : P ∈ A.pool a P :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.1,hu,hl⟩,Subset.rfl⟩
  have hx : exp (-((2 + 20 * a) * A.m * z)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine hx.trans ?_
  have hw := single_le_sum (f := fun Q => price D z ^ (Q \ P).card)
    (fun Q _ => pow_nonneg (price_nn _ _) _) hP
  simpa [mass] using hw

lemma recurrence (q : Scale d D a) (hz : a ≤ z) (hz' : z ≤ 1)
    {P : Finset B} (h : A.Ready a z P)
    (ih : ∀ S ∈ A.choices a z P,
      exp (-((2 + 20 * a) * A.m * shrink a z)) ≤ A.mass a (shrink a z) (P ∪ S)) :
    exp (-((2 + 20 * a) * A.m * z)) ≤ A.mass a z P := by
  have hb : 0 ≤ branch D a z := mul_nonneg (q.rate_pos hz).le (exp_pos _).le
  refine le_of_mul_le_mul_left ?_ (exp_pos (3 * step a * A.U P))
  refine le_trans ?_ (A.calendar q hz P)
  have hl := mul_le_mul_of_nonneg_right (A.one_round q hz hz' h)
    (exp_pos (-((2 + 20 * a) * A.m * shrink a z))).le
  refine le_trans ?_ (hl.trans ?_)
  · rw [← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    linarith [q.cost hz A.m_nonneg (A.vacant_upper q hz h)]
  · rw [sum_mul]
    exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (ih S hS) (pow_nonneg hb _)

lemma mass_lower (q : Scale d D a) (n : ℕ)
    (hz : a ≤ z) (hz' : z ≤ 1) (ht : z * exp (-step a) ^ n ≤ 2 * a)
    {P : Finset B} (h : A.Ready a z P) :
    exp (-((2 + 20 * a) * A.m * z)) ≤ A.mass a z P := by
  induction n generalizing z P with
  | zero =>
    rw [pow_zero,mul_one] at ht
    exact A.terminal q hz ht h
  | succ n ih =>
    by_cases hstop : z ≤ 2 * a
    · exact A.terminal q hz hstop h
    have hz₁ := q.shrink_lower (le_of_not_ge hstop)
    refine A.recurrence q hz hz' h ?_
    intro S hS
    refine ih hz₁ ((q.shrink_le hz).trans hz') ?_ (mem_filter.mp hS).2.2
    rw [pow_succ', ← mul_assoc] at ht
    exact ht

lemma mass_start (q : Scale d D a) :
    exp (-((2 + 20 * a) * A.m)) ≤ A.mass a 1 ∅ := by
  obtain ⟨n,hn⟩ := q.rounds
  simpa only [mul_one] using A.mass_lower q n q.one le_rfl
    (by simpa only [one_mul] using hn) (A.start q)

lemma point_weight (q : Scale d D a) {Q : Finset B} (h : Q ∈ A.finalSet a) :
    price D 1 ^ Q.card ≤ exp (-((1 - 3 * a) * A.m * log D)) := by
  have hm := (mem_filter.mp h).2.2.1
  unfold U at hm
  have hl := Real.log_nonneg q.D_one
  have he : price D 1 = exp (-log D) := by
    rw [exp_neg, exp_log q.Dpos]
    simp [price]
  rw [he, ← exp_nat_mul]
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hm hl]

/-- Lower bound on the number of large matchings with few uncovered
points on every line. The estimate does not depend on the number of lines. -/
theorem count_final (q : Scale d D a) :
    exp (A.m * (log D - 2 - (20 * a + 3 * a * log D))) ≤
      ((A.finalSet a).card : ℝ) := by
  have h := A.mass_start q
  have he : A.pool a ∅ = A.finalSet a := by ext; simp [pool]
  unfold mass at h
  simp only [he, sdiff_empty] at h
  have hm := h.trans (sum_le_sum (fun Q hQ => A.point_weight q hQ))
  rw [sum_const, nsmul_eq_mul] at hm
  refine le_of_mul_le_mul_right ?_ (exp_pos (-((1 - 3 * a) * A.m * log D)))
  refine le_trans ?_ hm
  rw [← exp_add]
  exact exp_le_exp.mpr (le_of_eq (by ring))

end Frame

end

end SpectralFactors.Nibble
