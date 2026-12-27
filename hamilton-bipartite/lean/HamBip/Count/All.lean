module

public import HamBip.Count.Arcs
public import HamBip.Zero.HamCount

/-!
# `ContainAll`, lemma 3.1 (b)
-/

@[expose] public section

namespace HamBip.Count

open Finset Real
open HamBip.Zero
open scoped Classical

/-- `(n / e) ^ k` is at most the falling factorial. -/
theorem desc_ge {n k : ℕ} (h : k ≤ n) : ((n : ℝ) / exp 1) ^ k ≤ n.descFactorial k := by
  have nat : n ^ k * k.factorial ≤ k ^ k * n.descFactorial k := by
    have e : k.factorial = ∏ i ∈ range k, (k - i) := by
      rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
    have p : ∀ a : ℕ, a ^ k = ∏ _i ∈ range k, a := fun a => by rw [prod_const, card_range]
    rw [e, Nat.descFactorial_eq_prod_range, p n, p k, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod' fun i hi => ?_
    have hi := mem_range.1 hi
    rw [Nat.mul_sub, Nat.mul_sub, mul_comm k n]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _
  have real : (n : ℝ) ^ k * k.factorial ≤ (k : ℝ) ^ k * n.descFactorial k := by exact_mod_cast nat
  have ex : (k : ℝ) ^ k ≤ exp 1 ^ k * k.factorial := by
    have := pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg _) k
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)] at this
    rwa [← exp_nat_mul, mul_one]
  have f : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_pow, div_le_iff₀ (pow_pos (exp_pos _) _)]
  refine le_of_mul_le_mul_right ?_ f
  refine real.trans ?_
  have := mul_le_mul_of_nonneg_right ex (Nat.cast_nonneg (n.descFactorial k))
  linarith

theorem fact_first {n k : ℕ} (h : k ≤ n) : ((n - k).factorial : ℝ) * ((n : ℝ) / exp 1) ^ k ≤ n.factorial := by
  rw [← Nat.factorial_mul_descFactorial h, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (desc_ge h) (Nat.cast_nonneg _)

theorem fact_second {n k : ℕ} (n2 : 2 ≤ n) (h : k ≤ n) :
    ((n - k - 1).factorial : ℝ) * ((n : ℝ) / (2 * exp 1)) ^ k ≤ (n - 1).factorial := by
  have e0 := exp_pos 1
  have q0 : (0 : ℝ) ≤ (n : ℝ) / (2 * exp 1) := by positivity
  rcases Nat.lt_or_ge k n with q | q
  · have c : (n : ℝ) / (2 * exp 1) ≤ ((n - 1 : ℕ) : ℝ) / exp 1 := by
      rw [div_le_div_iff₀ (by positivity) e0]
      have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
      have := mul_le_mul_of_nonneg_right this e0.le
      linarith
    have e : n - k - 1 = n - 1 - k := by omega
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 c k) (Nat.cast_nonneg _)) ?_
    exact fact_first (by omega)
  · have kn : k = n := le_antisymm h q
    subst kn
    have e : k - k - 1 = 0 := by omega
    rw [e, Nat.factorial_zero, Nat.cast_one, one_mul]
    have h1 := fact_first (le_refl k)
    rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul] at h1
    have two : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have f : (k.factorial : ℝ) = k * (k - 1).factorial := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    have e2 : (k : ℝ) / (2 * exp 1) = (k : ℝ) / exp 1 / 2 := by rw [div_div, mul_comm]
    rw [e2, div_pow, div_le_iff₀ (pow_pos (by norm_num) _)]
    refine h1.trans ?_
    rw [f, mul_comm]
    exact mul_le_mul_of_nonneg_left two (Nat.cast_nonneg _)

theorem containAll : ContainAll := by
  refine ⟨12, by norm_num, fun n hn S => ?_⟩
  have total : ((hp n).card : ℝ) = n.factorial * (n - 1).factorial := by exact_mod_cast hamCount n hn
  have e3 : exp 1 ≤ 3 := by
    have := exp_one_lt_d9
    linarith
  have e0 := exp_pos 1
  rcases Nat.lt_or_ge n 2 with q | n2
  · have n1 : n = 1 := by omega
    subst n1
    refine le_trans (Nat.cast_le.2 (card_filter_le _ _)) (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    exact one_le_pow₀ (by norm_num)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set x : ℝ := (n : ℝ) / (2 * exp 1) with hx
  have x0 : 0 < x := by positivity
  have each : ∀ T ∈ S.powerset, (NhT S T : ℝ) * x ^ S.card ≤ n.factorial * (n - 1).factorial := by
    intro T hT
    have hTS := mem_powerset.1 hT
    have rhs : (0 : ℝ) ≤ n.factorial * (n - 1).factorial := by positivity
    rcases eq_or_ne (NhT S T) 0 with z | nz
    · rw [z, Nat.cast_zero, zero_mul]; exact rhs
    have P := proper_of_ne nz
    have k1 : T.card ≤ n := by have := card_o1' P hTS; omega
    have k2 : (S \ T).card ≤ n := by have := card_o2' P hTS; omega
    have le : (NhT S T : ℝ) ≤ (n - T.card).factorial * (n - (S \ T).card - 1).factorial := by
      exact_mod_cast NhT_le hTS
    have split : S.card = T.card + (S \ T).card := by
      rw [add_comm, card_sdiff_add_card_eq_card hTS]
    have a : ((n - T.card).factorial : ℝ) * x ^ T.card ≤ n.factorial := by
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0.le ?_ _) (Nat.cast_nonneg _)) (fact_first k1)
      exact div_le_div_of_nonneg_left n0.le e0 (by linarith)
    have b := fact_second n2 k2
    rw [← hx] at b
    refine (mul_le_mul_of_nonneg_right le (pow_nonneg x0.le _)).trans ?_
    rw [split, pow_add]
    have := mul_le_mul a b (by positivity) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) this
    ring
  have sum : (((hp n).filter fun p => ∀ e ∈ S, edg p e.1 e.2).card : ℝ) * x ^ S.card ≤
      2 ^ S.card * (n.factorial * (n - 1).factorial) := by
    rw [sum_NhT n2, Nat.cast_sum, sum_mul]
    refine (sum_le_sum each).trans (le_of_eq ?_)
    rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [total]
  have c : (2 : ℝ) ≤ 12 / n * x := by
    have e : 12 / (n : ℝ) * x = 6 / exp 1 := by
      rw [hx]; field_simp; ring
    rw [e, le_div_iff₀ e0]
    linarith
  refine le_of_mul_le_mul_right (sum.trans ?_) (pow_pos x0 S.card)
  have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) c S.card)
    (show (0 : ℝ) ≤ n.factorial * (n - 1).factorial by positivity)
  rw [mul_pow] at this
  linarith

end HamBip.Count
