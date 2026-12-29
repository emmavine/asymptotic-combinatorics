module

public import Decomp.Large.Moments

@[expose] public section

/-!
# Typical outcomes of a product law

* `matrix_tail`: a sum of independent centred symmetric matrices is small except with probability at most `exp (-2 w)`.
* `entropy_le_card`: the entropy of a product law is at most `log 2 + log |A| + δ log |Ω|` when the complement of `A` has probability at most `δ < 1`.
-/

set_option linter.unusedSectionVars false

namespace Decomp.CountLarge

open Finset Matrix ArcMarginals Decomp.Large

noncomputable section

section Tail

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Tail bound**, by the moment of order `2 w`. -/
theorem matrix_tail (P : FinProd) {X : ∀ i, P.Ω i → Matrix n n ℝ} (hX : ∀ i a, (X i a)ᵀ = X i a) (h0 : ∀ i, ∑ a, P.p i a • X i a = 0) (V : P.ι → Matrix n n ℝ)
    (hV : ∀ i a a' f, qf ((X i a - X i a') * (X i a - X i a')) f ≤ qf (V i) f) {v : ℝ} (v0 : 0 < v) (hv : ∀ f, qf (∑ i, V i) f ≤ v * ∑ x, f x ^ 2)
    {w : ℕ} (hw : 1 ≤ w) (hN : (Fintype.card n : ℝ) ≤ Real.exp w) :
    P.prob (fun ω => ¬ ∀ f, |qf (total P X ω) f| ≤ 8 * √(v * w) * ∑ x, f x ^ 2) ≤ Real.exp (-(2 * w)) := by
  classical
  have h1 : ∀ p : ℕ, P.expect (fun ω => trace (total P X ω ^ (2 * p))) ≤ (2 * p * v) ^ p * Fintype.card n := by
    intro p
    induction p with
    | zero => simp [FinProd.expect, ← sum_mul, P.sum_weight]
    | succ p ih =>
      refine (moment_step hX h0 V hV hv p).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
      rw [← mul_assoc, pow_succ']
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
      · push_cast; exact mul_le_mul_of_nonneg_right (by linarith) v0.le
      · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by push_cast; linarith) v0.le) _
  have w0 : (0 : ℝ) < w := by exact_mod_cast hw
  set M := (64 * (v * w)) ^ w with hM
  have M0 : 0 < M := by positivity
  have sq : (8 * √(v * w)) ^ (2 * w) = M := by rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; norm_num [hM]
  -- Markov
  have h2 : P.prob (fun ω => ¬ ∀ f, |qf (total P X ω) f| ≤ 8 * √(v * w) * ∑ x, f x ^ 2) * M ≤ P.expect fun ω => trace (total P X ω ^ (2 * w)) := by
    rw [P.prob_eq, sum_mul]
    refine sum_le_sum fun ω _ => ?_
    have t0 := trace_even_nonneg (total_symm (P := P) hX ω) w
    by_cases c : ∀ f, |qf (total P X ω) f| ≤ 8 * √(v * w) * ∑ x, f x ^ 2
    swap
    · rw [if_pos c]
      refine mul_le_mul_of_nonneg_left ?_ (P.weight_nonneg ω)
      by_contra c'
      exact c fun f => qf_le_of_trace (total_symm hX ω) (p := w) (by omega) (by positivity) (by rw [sq]; exact (not_le.1 c').le) f
    · rw [if_neg (not_not.2 c), zero_mul]; exact mul_nonneg (P.weight_nonneg ω) t0
  have h3 : (2 * w * v) ^ w * (Fintype.card n : ℝ) ≤ Real.exp (-(2 * w)) * M := by
    have h4 : (Fintype.card n : ℝ) ≤ Real.exp 1 ^ w := by rw [← Real.exp_nat_mul, mul_one]; exact hN
    have h5 : Real.exp (-(2 * w)) = Real.exp (-2) ^ w := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h5, hM, ← mul_pow]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ w
    have h6 : Real.exp 1 ≤ 32 * Real.exp (-2) := by
      have h7 : Real.exp 1 = Real.exp (-2) * Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      have h8 : Real.exp 1 ^ 3 ≤ 32 := by
        have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
        refine this.trans (by norm_num)
      rw [h7, mul_comm (32 : ℝ)]
      exact mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * w * v)
    linarith
  exact le_of_mul_le_mul_right ((h2.trans (h1 w)).trans h3) M0

end Tail

section Entropy

/-- **Gibbs' inequality.** -/
lemma gibbs {Ω : Type} [Fintype Ω] (p q : Ω → ℝ) (p0 : ∀ ω, 0 ≤ p ω) (p1 : ∑ ω, p ω = 1) (q0 : ∀ ω, 0 < q ω) (q1 : ∑ ω, q ω ≤ 1) :
    ∑ ω, Real.negMulLog (p ω) ≤ ∑ ω, p ω * -Real.log (q ω) := by
  have h : ∀ ω, Real.negMulLog (p ω) ≤ p ω * -Real.log (q ω) + (q ω - p ω) := by
    intro ω
    rcases (p0 ω).eq_or_lt with c | c
    · rw [← c]; simp [(q0 ω).le]
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (q0 ω) c)
      rw [Real.log_div (q0 ω).ne' c.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 c.le
      have e : p ω * (q ω / p ω - 1) = q ω - p ω := by field_simp
      rw [Real.negMulLog]; nlinarith
  refine (sum_le_sum fun ω _ => h ω).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, p1]
  linarith

/-- The entropy of a product. -/
lemma entropy_prod (P : FinProd) : ∑ ω, Real.negMulLog (P.weight ω) = ∑ i, ∑ a, Real.negMulLog (P.p i a) := by
  have h1 : ∀ i, ∑ a, Real.negMulLog (P.p i a) = P.expect fun ω => -Real.log (P.p i (ω i)) := fun i => by
    rw [ExpectTools.expect_coord P i fun a => -Real.log (P.p i a)]
    exact sum_congr rfl fun a _ => by rw [Real.negMulLog]; ring
  rw [sum_congr rfl fun i _ => h1 i, ← expect_sum']
  refine sum_congr rfl fun ω _ => ?_
  by_cases c : P.weight ω = 0
  · rw [c]; simp
  · have h2 : ∀ i ∈ univ, P.p i (ω i) ≠ 0 := prod_ne_zero_iff.1 c
    have h3 : Real.log (P.weight ω) = ∑ i, Real.log (P.p i (ω i)) := Real.log_prod h2
    simp only [sum_neg_distrib, ← h3, Real.negMulLog]
    ring

/-- **A set of large probability is large.** -/
theorem entropy_le_card (P : FinProd) (A : Finset P.Outcome) {δ : ℝ} (hA : P.prob (fun ω => ω ∉ A) ≤ δ) (hδ : δ < 1) :
    A.Nonempty ∧ ∑ i, ∑ a, Real.negMulLog (P.p i a) ≤ Real.log 2 + Real.log #A + δ * Real.log (Fintype.card P.Outcome) := by
  classical
  have ne : A.Nonempty := by
    by_contra c
    rw [not_nonempty_iff_eq_empty] at c
    rw [P.prob_eq] at hA
    simp only [c, notMem_empty, not_false_eq_true, if_true, P.sum_weight] at hA
    linarith
  refine ⟨ne, ?_⟩
  have a0 : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
  have ab : (#A : ℝ) ≤ ((Fintype.card P.Outcome : ℕ) : ℝ) := by exact_mod_cast card_le_univ A
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((Fintype.card P.Outcome : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hB] at ab ⊢
  have b0 : 0 < B := a0.trans_le ab
  have b1 : 0 ≤ Real.log B := by
    refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ #A := by exact_mod_cast ne.card_pos
    linarith
  rw [← entropy_prod]
  refine (gibbs P.weight (fun ω => if ω ∈ A then (2 * #A : ℝ)⁻¹ else (2 * B)⁻¹) P.weight_nonneg P.sum_weight (fun ω => by split_ifs <;> positivity) ?_).trans ?_
  · rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    have h1 : (#A : ℝ) * (2 * #A : ℝ)⁻¹ = 1 / 2 := by field_simp
    have h2 : (#(univ.filter (· ∉ A)) : ℝ) * (2 * B)⁻¹ ≤ B * (2 * B)⁻¹ :=
      mul_le_mul_of_nonneg_right (by rw [hB]; exact_mod_cast card_le_univ _) (by positivity)
    have h3 : B * (2 * B)⁻¹ = 1 / 2 := by field_simp
    linarith
  · have h1 : ∀ ω, P.weight ω * -Real.log (if ω ∈ A then (2 * #A : ℝ)⁻¹ else (2 * B)⁻¹) ≤
        P.weight ω * (Real.log 2 + Real.log #A) + (if ω ∉ A then P.weight ω else 0) * Real.log B := by
      intro ω
      have w0 := P.weight_nonneg ω
      by_cases c : ω ∈ A
      · rw [if_pos c, if_neg (not_not.2 c), Real.log_inv, neg_neg, Real.log_mul two_ne_zero a0.ne']; linarith
      · rw [if_neg c, if_pos c, Real.log_inv, neg_neg, Real.log_mul two_ne_zero b0.ne']
        have : 0 ≤ Real.log #A := Real.log_nonneg (by exact_mod_cast ne.card_pos)
        nlinarith
    refine (sum_le_sum fun ω _ => h1 ω).trans ?_
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, P.sum_weight, one_mul, ← P.prob_eq (fun ω => ω ∉ A)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hA b1)

end Entropy

end

end Decomp.CountLarge
