module

public import RuskeySavage.Paths.Marks.Numbers

@[expose] public section

/-!
# The proposition on paths and their ends, the numerical conditions hold for `n` large
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Pl

open Finset SimpleGraph RuskeySavage Filter Topology Mk

/-- Numerical conditions of the proposition on paths and their ends. `ε = ε'`, `L = L₀`, and `K₁` is the constant of
the choice theorem. -/
structure PlNum (c a B K₁ : ℝ) (n : ℕ) : Prop where
  large : 604 ≤ n
  eps0 : 0 < epsCut n
  eps1 : epsCut n ≤ 1 / 10
  small : (n : ℝ) ^ (-a) * (2 + 2 * epsCut n * lenCut n) ≤ 1 / 400
  small' : (n : ℝ) ^ (-a) * (2 + 2 * epsCut n * lenCut n) ^ 2 ≤ 1 / 2
  quot : 6 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-(a / 2))
  marks : (n : ℝ) ^ (-(B + 2)) ≤ c * (n : ℝ) ^ (-(1 / 5) : ℝ)
  err : K₁ * (n : ℝ) ^ (-(a / 2 / 4)) ≤ 1 / 2
  dem : (2 : ℝ) + 2 * (max 8 ⌈2 * epsCut n * lenCut n⌉₊ : ℕ) ≤ (2 * B + 30) * (1 + Real.log n) ^ (2 * B + 30)
  block : (2 + 2 * epsCut n * lenCut n) ≤ n * epsCut n
  low : (n : ℝ)⁻¹ ≤ epsCut n / 2

set_option maxHeartbeats 1000000 in
/-- The conditions hold for `n` large. -/
theorem eventually_plNum {c a B K₁ : ℝ} (hc : 0 < c) (ha : 0 < a) (hB : 0 < B) (hK : 0 < K₁) :
    ∀ᶠ n : ℕ in atTop, PlNum c a B K₁ n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hz : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => (n : ℝ) ^ (-c)) atTop (𝓝 0) := fun c hc =>
    (tendsto_rpow_neg_atTop hc).comp hcast
  have c1 := eventually_rpow_le (c := 1 / 6) (α := -a) (β := -(a / 2)) (by norm_num) (by linarith)
  have c2 := eventually_rpow_le (c := c) (α := -(B + 2)) (β := -(1 / 5)) hc (by linarith)
  have c3 := eventually_rpow_le (c := 1 / 2 / K₁) (α := -(a / 2 / 4)) (β := 0) (by positivity) (by linarith)
  have c4 := eventually_rpow_le (c := 1) (α := -1) (β := -(6 / 1000)) one_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 604, (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 64,
    (hz (6 / 1000) (by norm_num)).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
    c1, c2, c3, c4, ev_log 3 (r := a) (c := 1 / 2000) ha (by norm_num),
    ev_log 6 (r := a) (c := 1 / 50) ha (by norm_num), ev_log 3 (r := 1 / 2) (c := 1) (by norm_num) one_pos]
    with n g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast g1
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  simp only [Function.comp_apply] at g2
  set l := Real.log n with hl
  have hl0 : 0 < l := by linarith
  have hle : ∀ q r : ℝ, q ≤ r → (n : ℝ) ^ q ≤ (n : ℝ) ^ r := fun q r h =>
    Real.rpow_le_rpow_of_exponent_le hn1 h
  set δ := deltaP n with hδ
  have hδeq : δ = (n : ℝ) ^ (-(6 / 1000 : ℝ)) := deltaP_eq
  have hδ0 : 0 < δ := by rw [hδeq]; exact Real.rpow_pos_of_pos hn0 _
  have hε0 : 0 < 10 * δ := by positivity
  have hε1 : 10 * δ ≤ 1 / 10 := by rw [hδeq]; linarith
  obtain ⟨hw1, hw2⟩ := epsCut_bounds hε0 hε1 g2
  set ε := epsCut n with hε
  have e0 : 9 * δ ≤ ε := by linarith
  have e1 : ε ≤ 10 * δ := by linarith
  have hεp : 0 < ε := by linarith
  -- `2 ε L₀ ≤ 2 (log n)³ + 1`
  have hL : 2 * ε * lenCut n ≤ 2 * l ^ 3 + 1 := by
    have h1 : (lenCut n : ℝ) < (10 * δ)⁻¹ * l ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (10 * δ) * (10 * δ)⁻¹ = 1 := mul_inv_cancel₀ hε0.ne'
    calc 2 * ε * lenCut n ≤ 2 * (10 * δ) * ((10 * δ)⁻¹ * l ^ 3 + 1) :=
          mul_le_mul (by linarith) h1.le (Nat.cast_nonneg _) (by linarith)
      _ = 2 * ((10 * δ) * (10 * δ)⁻¹) * l ^ 3 + 2 * (10 * δ) := by ring
      _ ≤ _ := by rw [h2]; linarith
  have hL0 : 0 ≤ 2 * ε * lenCut n := by positivity
  have hl3 : 1 ≤ l ^ 3 := one_le_pow₀ (by linarith)
  have hmass : 2 + 2 * ε * lenCut n ≤ 5 * l ^ 3 := by linarith
  have hη : (n : ℝ) ^ (-a) * (n : ℝ) ^ a = 1 := by
    rw [← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero]
  have hη0 : 0 < (n : ℝ) ^ (-a) := Real.rpow_pos_of_pos hn0 _
  have hinv : (n : ℝ) ^ (-1 : ℝ) = (n : ℝ)⁻¹ := Real.rpow_neg_one _
  rw [Real.rpow_zero] at g6
  refine ⟨g1, hεp, by linarith, ?_, ?_, by linarith, g5, ?_, ?_, ?_, ?_⟩
  · calc (n : ℝ) ^ (-a) * (2 + 2 * ε * lenCut n) ≤ (n : ℝ) ^ (-a) * (5 * (1 / 2000 * (n : ℝ) ^ a)) :=
          mul_le_mul_of_nonneg_left (by linarith) hη0.le
      _ = 1 / 400 * ((n : ℝ) ^ (-a) * (n : ℝ) ^ a) := by ring
      _ = 1 / 400 := by rw [hη, mul_one]
  · calc (n : ℝ) ^ (-a) * (2 + 2 * ε * lenCut n) ^ 2 ≤ (n : ℝ) ^ (-a) * (5 * l ^ 3) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hmass 2) hη0.le
      _ = 25 * ((n : ℝ) ^ (-a) * l ^ 6) := by ring
      _ ≤ 25 * ((n : ℝ) ^ (-a) * (1 / 50 * (n : ℝ) ^ a)) := by
          have := mul_le_mul_of_nonneg_left g9 hη0.le; linarith
      _ = 1 / 2 * ((n : ℝ) ^ (-a) * (n : ℝ) ^ a) := by ring
      _ = 1 / 2 := by rw [hη, mul_one]
  · rw [mul_one, le_div_iff₀ hK] at g6
    linarith
  · -- demands of a block
    have h1 : ((max 8 ⌈2 * ε * lenCut n⌉₊ : ℕ) : ℝ) ≤ 8 + (2 * l ^ 3 + 2) := by
      have h2 : (⌈2 * ε * lenCut n⌉₊ : ℝ) < 2 * ε * lenCut n + 1 := Nat.ceil_lt_add_one hL0
      push_cast
      refine max_le (by linarith) (by linarith)
    have h3 : (1 + l) ^ (3 : ℕ) ≤ (1 + l) ^ (2 * B + 30) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h4 : 1 + l ^ 3 ≤ (1 + l) ^ (3 : ℕ) := by nlinarith [sq_nonneg l]
    calc (2 : ℝ) + 2 * (max 8 ⌈2 * ε * lenCut n⌉₊ : ℕ) ≤ 30 * (1 + l ^ 3) := by linarith
      _ ≤ (2 * B + 30) * (1 + l) ^ (2 * B + 30) :=
          mul_le_mul (by linarith) (h4.trans h3) (by positivity) (by linarith)
  · have h1 : l ^ 3 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have h2 : (n : ℝ) * δ = (n : ℝ) ^ (994 / 1000 : ℝ) := by
      rw [hδeq]; nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0]; norm_num
    have h3 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ n * δ := by rw [h2]; exact hle _ _ (by norm_num)
    have h4 : (n : ℝ) * (9 * δ) ≤ n * ε := mul_le_mul_of_nonneg_left e0 hn0.le
    linarith
  · rw [hinv, one_mul, ← hδeq] at g7
    linarith

end Combined.Proofs.Pl
