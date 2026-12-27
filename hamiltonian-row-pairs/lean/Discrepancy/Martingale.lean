module

public import Discrepancy.Remove

/-!
# Lemma 4: the number of edges of `Y × Z` in one random matching is subgaussian with variance `|Y||Z|/n`

The columns of `Y` are revealed one at a time; the increments are controlled by lemma 3.
-/

@[expose] public section

namespace Discrepancy

open Finset Equiv

variable {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G] {A B : Finset (Fin n)} {d : ℕ}

/-- One exponential increment: a bounded variable with small mean square around one of its values. -/
theorem exp_step {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (x lam μ M V : ℝ) (w0 : ∀ i ∈ s, 0 ≤ w i)
    (w1 : ∑ i ∈ s, w i = 1) (hμ : μ = ∑ i ∈ s, w i * f i) (bd : ∀ i ∈ s, |f i - x| ≤ M) (hl : |lam| ≤ 1)
    (var : ∑ i ∈ s, w i * (f i - x) ^ 2 ≤ V) :
    ∑ i ∈ s, w i * Real.exp (lam * (f i - μ)) ≤ Real.exp (Real.exp (2 * M) * lam ^ 2 * V) := by
  have mean : ∑ i ∈ s, w i * (f i - μ) = 0 := by
    simp only [mul_sub]
    rw [sum_sub_distrib, ← hμ, ← sum_mul, w1, one_mul, sub_self]
  have μx : |μ - x| ≤ M := by
    have e : μ - x = ∑ i ∈ s, w i * (f i - x) := by
      simp only [mul_sub]
      rw [sum_sub_distrib, ← hμ, ← sum_mul, w1, one_mul]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ s, |w i * (f i - x)| ≤ ∑ i ∈ s, w i * M := sum_le_sum fun i hi => by
          rw [abs_mul, abs_of_nonneg (w0 i hi)]
          exact mul_le_mul_of_nonneg_left (bd i hi) (w0 i hi)
      _ = M := by rw [← sum_mul, w1, one_mul]
  have var' : ∑ i ∈ s, w i * (f i - μ) ^ 2 ≤ V := by
    have e : ∑ i ∈ s, w i * (f i - μ) ^ 2 = ∑ i ∈ s, w i * (f i - x) ^ 2 - (μ - x) ^ 2 := by
      have h : ∀ i ∈ s, w i * (f i - μ) ^ 2 =
          w i * (f i - x) ^ 2 - 2 * (μ - x) * (w i * (f i - μ)) - (μ - x) ^ 2 * w i := fun i _ => by ring
      rw [sum_congr rfl h, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, mean, w1]
      ring
    rw [e]
    linarith [sq_nonneg (μ - x)]
  set K := Real.exp (2 * M) with hK
  have point : ∀ i ∈ s, w i * Real.exp (lam * (f i - μ)) ≤
      w i + lam * (w i * (f i - μ)) + K * lam ^ 2 * (w i * (f i - μ) ^ 2) := by
    intro i hi
    have le : |lam * (f i - μ)| ≤ 2 * M := by
      rw [abs_mul]
      have h1 : |f i - μ| ≤ 2 * M := by
        have := abs_sub (f i - x) (μ - x)
        rw [show f i - x - (μ - x) = f i - μ by ring] at this
        linarith [bd i hi]
      calc |lam| * |f i - μ| ≤ 1 * (2 * M) := mul_le_mul hl h1 (abs_nonneg _) zero_le_one
        _ = 2 * M := one_mul _
    have key : ∀ t : ℝ, |t| ≤ 2 * M → Real.exp t ≤ 1 + t + K * t ^ 2 := by
      intro t ht
      have M0 : 0 ≤ 2 * M := (abs_nonneg t).trans ht
      have K1 : 1 ≤ K := Real.one_le_exp M0
      rcases le_or_gt |t| 1 with h | h
      · have := Real.abs_exp_sub_one_sub_id_le h
        have a := (le_abs_self _).trans this
        nlinarith [sq_nonneg t]
      · have a : Real.exp t ≤ K := Real.exp_le_exp.2 ((le_abs_self t).trans ht)
        have b : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
        have c : K ≤ K * t ^ 2 := le_mul_of_one_le_right (by linarith) b
        rcases le_or_gt 0 t with p | p
        · linarith
        · have : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 p.le
          have d' : -t ≤ t ^ 2 := by
            have : 1 ≤ -t := by rw [abs_of_neg p] at h; linarith
            nlinarith
          have : t ^ 2 ≤ K * t ^ 2 := le_mul_of_one_le_left (sq_nonneg _) K1
          linarith
    refine (mul_le_mul_of_nonneg_left (key _ le) (w0 i hi)).trans (le_of_eq ?_)
    ring
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, mean, w1, mul_zero, add_zero]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have : K * lam ^ 2 * (∑ i ∈ s, w i * (f i - μ) ^ 2) ≤ K * lam ^ 2 * V :=
    mul_le_mul_of_nonneg_left var' (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  linarith

end Discrepancy
