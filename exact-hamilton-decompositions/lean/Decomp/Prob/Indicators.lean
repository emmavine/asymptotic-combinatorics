module

public import Decomp.Prob.Moments

@[expose] public section

/-!
# Weighted sums of dependent indicators (Lemma 6.3 of the article)

Outside of an exceptional event, the replacement of one variable changes at most `L₁` indicators, and for each indicator the sum over
the variables of the conditional probabilities of a change is at most `L₂`. Always, each indicator reads at most `s` variables.
-/

noncomputable section

namespace Decomp.Prob

open Finset Function ArcMarginals

variable {P : FinProd} {α : Type*}

open Classical in
/-- A weighted sum of indicators. -/
def wsum (S : Finset α) (w : α → ℝ) (ξ : α → P.Outcome → Prop) (ω : P.Outcome) : ℝ := ∑ x ∈ S, w x * if ξ x ω then 1 else 0

open Classical in
/-- The sum over the variables of the conditional probabilities that the event changes. -/
def flips (ξ : P.Outcome → Prop) (ω : P.Outcome) : ℝ := ∑ i, ∑ b, if ¬ (ξ ω ↔ ξ (update ω i b)) then P.p i b else 0

/-- An event that reads at most `s` variables. -/
lemma flips_le_card {ξ : P.Outcome → Prop} {T : Finset P.ι} (h : P.DependsOn ξ ↑T) (ω : P.Outcome) : flips ξ ω ≤ #T := by
  classical
  have h1 (i : P.ι) : (∑ b, if ¬ (ξ ω ↔ ξ (update ω i b)) then P.p i b else 0) ≤ if i ∈ T then 1 else 0 := by
    split_ifs with hi
    · refine le_trans (sum_le_sum (g := fun b => P.p i b) fun b _ => ?_) (P.p_sum i).le
      split_ifs
      · exact P.p_nonneg i b
      · exact le_rfl
    · refine le_of_eq (sum_eq_zero fun b _ => if_neg (not_not.mpr ?_))
      exact iff_of_eq (h _ _ fun j hj => by rw [update_of_ne]; rintro rfl; exact hi hj)
  unfold flips
  refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
  simp

open Classical in
/-- If at most `N` of the indicators change, whatever variable is replaced. -/
lemma influence_wsum_le (S : Finset α) (w : α → ℝ) (ξ : α → P.Outcome → Prop) (ω : P.Outcome) {N L : ℝ}
    (hN : ∀ i b, (#{x ∈ S | ¬ (ξ x ω ↔ ξ x (update ω i b))} : ℝ) ≤ N) (hN0 : 0 ≤ N) (hL : ∀ x ∈ S, flips (ξ x) ω ≤ L) :
    influence (wsum S w ξ) ω ≤ N * L * ∑ x ∈ S, w x ^ 2 := by
  have h1 (i : P.ι) (b : P.Ω i) : (wsum S w ξ ω - wsum S w ξ (update ω i b)) ^ 2 ≤
      N * ∑ x ∈ S, w x ^ 2 * if ¬ (ξ x ω ↔ ξ x (update ω i b)) then 1 else 0 := by
    have h2 : wsum S w ξ ω - wsum S w ξ (update ω i b) =
        ∑ x ∈ S with ¬ (ξ x ω ↔ ξ x (update ω i b)), w x * ((if ξ x ω then 1 else 0) - if ξ x (update ω i b) then 1 else 0) := by
      unfold wsum
      rw [← sum_sub_distrib, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h3 : ξ x ω <;> by_cases h4 : ξ x (update ω i b) <;> simp [h3, h4]
    rw [h2]
    refine sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul_of_nonneg_right (hN i b) (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hN0
    rw [sum_filter]
    refine sum_le_sum fun x _ => ?_
    by_cases h3 : ξ x ω <;> by_cases h4 : ξ x (update ω i b) <;> simp [h3, h4]
  have h3 : influence (wsum S w ξ) ω ≤
      ∑ i, ∑ b, P.p i b * (N * ∑ x ∈ S, w x ^ 2 * if ¬ (ξ x ω ↔ ξ x (update ω i b)) then 1 else 0) :=
    sum_le_sum fun i _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h1 i b) (P.p_nonneg i b)
  have h4 : ∑ i, ∑ b, P.p i b * (N * ∑ x ∈ S, w x ^ 2 * if ¬ (ξ x ω ↔ ξ x (update ω i b)) then 1 else 0) =
      N * ∑ x ∈ S, w x ^ 2 * flips (ξ x) ω := by
    unfold flips
    simp only [mul_sum]
    have h5 (i : P.ι) : ∑ b, ∑ x ∈ S, P.p i b * (N * (w x ^ 2 * if ¬ (ξ x ω ↔ ξ x (update ω i b)) then 1 else 0)) =
        ∑ x ∈ S, ∑ b, N * (w x ^ 2 * if ¬ (ξ x ω ↔ ξ x (update ω i b)) then P.p i b else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    simp only [h5]
    exact sum_comm
  rw [h4] at h3
  refine h3.trans ?_
  rw [mul_assoc, mul_sum _ _ L]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) hN0
  rw [mul_comm L]
  exact mul_le_mul_of_nonneg_left (hL x hx) (sq_nonneg _)

open Classical in
/-- **Moments of weighted sums of dependent indicators**, with an exceptional event. The order is `q = 2 ^ (k + 1)`. -/
theorem moment_indicators (S : Finset α) (w : α → ℝ) (ξ : α → P.Outcome → Prop) (Good : P.Outcome → Prop) {L₁ L₂ s σ : ℝ} (k : ℕ)
    (h1 : ∀ ω, Good ω → ∀ i b, (#{x ∈ S | ¬ (ξ x ω ↔ ξ x (update ω i b))} : ℝ) ≤ L₁)
    (h2 : ∀ ω, Good ω → ∀ x ∈ S, flips (ξ x) ω ≤ L₂) (h3 : ∀ ω, ∀ x ∈ S, flips (ξ x) ω ≤ s) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hs : 0 ≤ s) (hσ : 0 < σ) (hw : ∑ x ∈ S, w x ^ 2 ≤ σ) (hG : P.prob (fun ω => ¬ Good ω) * max 1 (#S * s) ^ 2 ^ k ≤ 1) :
    P.expect (fun ω => |wsum S w ξ ω - P.expect (wsum S w ξ)| ^ (2 * 2 ^ k)) ≤ (8 * (2 ^ k) ^ 2 * (L₁ * L₂ * σ)) ^ 2 ^ k := by
  have hB : 0 < L₁ * L₂ * σ := by positivity
  have h := moment_le (wsum S w ξ) (B := 2 * (L₁ * L₂ * σ)) (by positivity) k fun j hj => by
    set M := max 1 (#S * s) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hpt : ∀ ω, influence (wsum S w ξ) ω ^ 2 ^ j ≤
        (L₁ * L₂ * σ) ^ 2 ^ j + (L₁ * L₂ * σ) ^ 2 ^ j * M ^ 2 ^ k * if ¬ Good ω then 1 else 0 := by
      intro ω
      by_cases hω : Good ω
      · rw [if_neg (not_not.mpr hω), mul_zero, add_zero]
        refine pow_le_pow_left₀ (influence_nonneg _ _) ?_ _
        refine (influence_wsum_le S w ξ ω (h1 ω hω) (by linarith) (h2 ω hω)).trans ?_
        exact mul_le_mul_of_nonneg_left hw (by positivity)
      · rw [if_pos hω, mul_one]
        refine le_add_of_nonneg_of_le (by positivity) ?_
        have h5 : influence (wsum S w ξ) ω ≤ L₁ * L₂ * σ * M := by
          refine (influence_wsum_le S w ξ ω (N := #S) (fun i b => ?_) (Nat.cast_nonneg _) (h3 ω)).trans ?_
          · exact_mod_cast card_filter_le _ _
          calc _ ≤ M * σ := mul_le_mul (le_max_right _ _) hw (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            _ ≤ M * (L₁ * L₂ * σ) := by
                refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hσ.le ?_) (by positivity)
                exact one_le_mul_of_one_le_of_one_le hL₁ hL₂
            _ = _ := mul_comm _ _
        refine (pow_le_pow_left₀ (influence_nonneg _ _) h5 _).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (Nat.pow_le_pow_right (by norm_num) hj)) (by positivity)
    refine (ExpectTools.expect_mono'' P hpt).trans ?_
    rw [expect_add, P.expect_const, ExpectTools.expect_const_mul'', ← FinProd.prob_eq_expect P (fun ω => ¬ Good ω)]
    have h6 : (L₁ * L₂ * σ) ^ 2 ^ j * M ^ 2 ^ k * P.prob (fun ω => ¬ Good ω) ≤ (L₁ * L₂ * σ) ^ 2 ^ j := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (by rw [mul_comm]; exact hG)
    have h7 : (2 : ℝ) ≤ 2 ^ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
        _ ≤ 2 ^ 2 ^ j := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
    rw [mul_pow 2]
    have h8 : 0 < (L₁ * L₂ * σ) ^ 2 ^ j := by positivity
    nlinarith
  refine h.trans_eq (congrArg (· ^ 2 ^ k) ?_)
  ring

/-- **Deviation**, by Markov's inequality for the moment of order `2 ^ (k + 1)`. -/
theorem tail_of_moment (F : P.Outcome → ℝ) {δ M : ℝ} (hδ : 0 < δ) (k : ℕ)
    (h : P.expect (fun ω => |F ω - P.expect F| ^ (2 * 2 ^ k)) ≤ M ^ 2 ^ k) :
    P.prob (fun ω => δ < |F ω - P.expect F|) ≤ (M / δ ^ 2) ^ 2 ^ k := by
  classical
  rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul]
  refine le_trans ?_ h
  rw [FinProd.prob_eq_expect, mul_comm, ← ExpectTools.expect_const_mul'']
  refine ExpectTools.expect_mono'' P fun ω => ?_
  split_ifs with h1
  · rw [mul_one]; exact pow_le_pow_left₀ hδ.le h1.le _
  · rw [mul_zero]; positivity

end Decomp.Prob
