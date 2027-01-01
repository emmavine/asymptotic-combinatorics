module

public import BlockLaws.Outer.Statement
public import BlockLaws.Exposure.Average

@[expose] public section

/-!
# Paying for two exact margins

The pointwise comparison of the two measures is enough for any
nonnegative integrand. Elementary exponential estimates give a single
threshold for all admissible numbers of colours.
-/

namespace BlockLaws.Outer

open Finset Real Model Exposure

noncomputable section

variable {n i j : ℕ} {s : Sizes i} {t : Sizes j} {c K x : ℝ}

theorem conditioned (hn : 0 < n) (hs : Valid n s) (ht : Valid n t)
    (f : Paint n i → Paint n j → ℝ) (hf : ∀ X Y, 0 ≤ f X Y) :
    avg (uniform n s) (fun X => avg (uniform n t) (f X)) ≤
      price n i * price n j * avg (iid (prob n s)) (fun X => avg (iid (prob n t)) (f X)) := by
  simp only [avg,mul_sum]
  refine sum_le_sum fun X _ => sum_le_sum fun Y _ => ?_
  have h := mul_le_mul (uniform_le hs hn X) (uniform_le ht hn Y)
    ((uniform_law ht hn).1 Y) (mul_nonneg (price_pos _ _).le ((hs.law hn).samples.1 X))
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (hf X Y)).trans_eq (by ring)

theorem order_price (hn : 0 < n) : (n:ℝ) + 1 ≤ exp (161 * scale n) := by
  have hx := scale_ge hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ : (n:ℝ) ≤ exp (160 * scale n) := by
    calc
      _ = scale n ^ 160 := (scale_full n).symm
      _ ≤ exp (scale n) ^ 160 :=
        pow_le_pow_left₀ (scale_pos hn).le (by linarith [add_one_le_exp (scale n)]) _
      _ = exp (160 * scale n) := by rw [← exp_nat_mul]; norm_num
  have h₁ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  calc
    _ ≤ 2 * (n:ℝ) := by linarith
    _ ≤ exp 1 * exp (160 * scale n) :=
      mul_le_mul h₁ h₀ (Nat.cast_nonneg _) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith

theorem margin_price (hn : 0 < n) (hs : Valid n s) :
    price n i ≤ exp (161 * scale n ^ 5) := by
  have hx := scale_pos hn
  refine (pow_le_pow_left₀ (by positivity) (order_price hn) (i+1)).trans ?_
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_succ]
  exact (mul_le_mul_of_nonneg_right (hs.card hn) (by positivity)).trans_eq (by ring)

theorem price_pair (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) :
    price n i * price n j ≤ exp (322 * scale n ^ 5) := by
  refine (mul_le_mul (margin_price hn hs) (margin_price hn ht)
    (price_pos _ _).le (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem cost_exponent (hc : 0 < c) (hK : 0 < K) (hx : 1 ≤ x)
    (h : (322 + 3*K) / c ≤ x) : 322*x^5 + 3*K ≤ c*x^14 := by
  have ht := (div_le_iff₀ hc).mp h
  calc
    _ ≤ (322+3*K) * x^5 := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)) _
    _ ≤ (x*c) * x^5 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = c*x^6 := by ring
    _ ≤ c*x^14 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) hc.le

theorem absorb (hn : 0 < n) (hs : Valid n s) (ht : Valid n t) (hc : 0 < c) (hK : 0 < K)
    (h : (322 + 3*K) / c ≤ scale n) :
    price n i * price n j * (K * (3 * exp (-(2*c*scale n^14)))) ≤ exp (-(c*scale n^14)) := by
  have he : 3*K ≤ exp (3*K) := by linarith [add_one_le_exp (3*K)]
  calc
    _ = price n i * price n j * (3*K) * exp (-(2*c*scale n^14)) := by ring
    _ ≤ exp (322*scale n^5) * exp (3*K) * exp (-(2*c*scale n^14)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (price_pair hn hs ht) he (by positivity) (exp_pos _).le) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,← exp_add,exp_le_exp]
      linarith [cost_exponent hc hK (scale_ge hn) h]

theorem threshold (hc : 0 < c) (hK : 0 < K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, K ≤ scale n ∧ (322 + 3*K) / c ≤ scale n := by
  let R := max K ((322 + 3*K)/c)
  obtain ⟨N,hN⟩ := exists_nat_gt (R^160)
  refine ⟨max 1 N,le_max_left _ _, ?_⟩
  intro n hn
  have ht : R ≤ scale n := scale_cut (hK.le.trans (le_max_left _ _))
    (hN.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  exact ⟨(le_max_left _ _).trans ht, (le_max_right _ _).trans ht⟩

end
end BlockLaws.Outer
