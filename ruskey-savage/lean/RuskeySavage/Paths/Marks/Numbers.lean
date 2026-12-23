module

public import RuskeySavage.Paths.Marks.Tests

@[expose] public section

/-!
# The marking proposition, the numerical conditions hold for `n` large
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Proofs.Mk

open Finset SimpleGraph RuskeySavage Filter Topology

/-- `(log n)^k ≤ c n^r` for `n` large. -/
lemma ev_log (k : ℕ) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ k ≤ c * (n : ℝ) ^ r := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h2 := Real.log_nonneg hn1'
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn
  exact hn

/-- `n^r ≤ 2^{freeExp · n}` for `n` large. -/
lemma ev_two (r : ℝ) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ r ≤ (2 : ℝ) ^ (freeExp * (n : ℝ)) := by
  have hb : 0 < Real.log 2 * freeExp := log_free_pos
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r (Real.log 2 * freeExp) hb).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually (ge_mem_nhds one_pos)] with n hn
  simp only [Function.comp_apply] at hn
  have h2 : (2 : ℝ) ^ (freeExp * (n : ℝ)) = Real.exp (Real.log 2 * freeExp * n) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
  rw [h2]
  have h3 : Real.exp (-(Real.log 2 * freeExp) * n) * Real.exp (Real.log 2 * freeExp * n) = 1 := by
    rw [← Real.exp_add]; simp
  calc (n : ℝ) ^ r = (n : ℝ) ^ r * (Real.exp (-(Real.log 2 * freeExp) * n) * Real.exp (Real.log 2 * freeExp * n)) := by
        rw [h3, mul_one]
    _ = (n : ℝ) ^ r * Real.exp (-(Real.log 2 * freeExp) * n) * Real.exp (Real.log 2 * freeExp * n) := by ring
    _ ≤ 1 * Real.exp (Real.log 2 * freeExp * n) := mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = _ := one_mul _

/-- `2 e^{-x} ≤ e^{-y}` if `y + 1 ≤ x`. -/
lemma two_exp_le' {x y : ℝ} (h : y + 1 ≤ x) : 2 * Real.exp (-x) ≤ Real.exp (-y) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * Real.exp (-x) ≤ Real.exp 1 * Real.exp (-x) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (1 + -x) := by rw [← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- All the numerical conditions of the marking proposition. `j` is the number of steps, `C` the exponent of the
families of tests. -/
structure AllNum (a B C : ℝ) (j n : ℕ) : Prop where
  mark : MarkNum a B j n
  recv : RecvNum a (B + 3) C (10 * deltaP n) (1 / (100 * (j + 1))) j n
  theta : (n : ℝ) ^ (-(1 / 10) : ℝ) ≤ piP n ^ 16
  rowsL : 2 * Real.exp (-((n : ℝ) / 4 * ((n : ℝ) ^ (-(1 / 10) : ℝ)) ^ 2 / 128)) ≤
    Real.exp (-(Real.log n) ^ 2)
  rowsG : ∀ x : ℝ, (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ x →
    2 * Real.exp (-(x / 100 * ((n : ℝ) ^ (-(1 / 10) : ℝ)) ^ 2 / 128)) ≤ Real.exp (-x * (n : ℝ) ^ (-C))
  bal : ∀ x : ℝ, (2 : ℝ) ^ (freeExp * (n : ℝ)) ≤ x →
    2 * Real.exp (-(2 * (x * (n : ℝ) ^ (-(2 * B + 3))) ^ 2 / x)) ≤ Real.exp (-x * (n : ℝ) ^ (-C))
  len : (lenCut n : ℝ) ≤ (n : ℝ) ^ C
  len' : Real.log n ^ 2 ≤ piP n * lenCut n
  n16 : (n : ℝ) * 16 ≤ (n : ℝ) ^ C
  n5 : ((2 * (n + 1) ^ 3 * n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ C
  half : (n : ℝ) ≤ (2 : ℝ) ^ (freeExp * (n : ℝ))

lemma pow_bound {n k : ℕ} (hn : 4 ≤ n) {C : ℝ} (hC : (2 * k + 1 : ℝ) ≤ C) :
    ((2 * (n + 1) ^ k * 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ C := by
  have hn1 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 2 * (n + 1) ^ k * 2 ≤ n ^ (2 * k + 1) := by
    calc 2 * (n + 1) ^ k * 2 = 4 * (n + 1) ^ k := by ring
      _ ≤ n * (n ^ 2) ^ k := Nat.mul_le_mul hn (Nat.pow_le_pow_left (by nlinarith) k)
      _ = _ := by rw [← pow_mul]; ring
  calc ((2 * (n + 1) ^ k * 2 : ℕ) : ℝ) ≤ ((n ^ (2 * k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (n : ℝ) ^ ((2 * k + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hC)

set_option maxHeartbeats 1000000 in
/-- The conditions hold for `n` large. -/
theorem eventually_allNum {a B C : ℝ} (ha : 0 < a) (hB : 0 < B) {j : ℕ}
    (hC : 2 * ((j : ℝ) + 1) + 4 * B + 20 ≤ C) : ∀ᶠ n : ℕ in atTop, AllNum a B C j n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hz : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => (n : ℝ) ^ (-c)) atTop (𝓝 0) := fun c hc =>
    (tendsto_rpow_neg_atTop hc).comp hcast
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set t : ℝ := 1 / (100 * (j + 1)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
  have c1 := eventually_rpow_le (c := 1 / 16) (α := -a) (β := -(a / 2)) (by norm_num) (by linarith)
  have c2 := eventually_rpow_le (c := 1 / 25600) (α := -1) (β := -(1 / 5)) (by norm_num) (by norm_num)
  have c3 := eventually_rpow_le (c := 1 / 25600) (α := 0) (β := 4 / 5) (by norm_num) (by norm_num)
  have c4 := eventually_rpow_le (c := t ^ 2 / 32) (α := 0) (β := a) (by positivity) ha
  filter_upwards [eventually_ge_atTop 604, (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 64,
    (hz a ha).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 30000)), c1,
    eventually_openNum (a := 1) (B := 0) (C := 0) (p := 3) one_pos le_rfl le_rfl le_rfl (by norm_num) 0,
    hcast.eventually_ge_atTop (100 * (2 * j + 17)), hcast.eventually_ge_atTop ((8 * j * 4 : ℝ) ^ ((j : ℝ) / 2)),
    ev_log 2 (c := t ^ 2 / 32) ha (by positivity), c4, ev_log 16 (r := 4 / 1000) (c := 1) (by norm_num) one_pos,
    ev_log 2 (r := 4 / 5) (c := 1 / 1024) (by norm_num) (by norm_num),
    eventually_rpow_le (c := 1 / 1024) (α := 0) (β := 4 / 5) (by norm_num) (by norm_num), c2, c3,
    ev_two 1, ev_two (2 * (2 * B + 3)), ev_log 3 (r := 1 / 2) (c := 1) (by norm_num) one_pos]
    with n g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17
  have hn604 : (604 : ℝ) ≤ n := by exact_mod_cast g1
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  simp only [Function.comp_apply] at g2
  set l := Real.log n with hl
  have hl0 : 0 < l := by linarith
  have hle : ∀ q r : ℝ, q ≤ r → (n : ℝ) ^ q ≤ (n : ℝ) ^ r := fun q r h =>
    Real.rpow_le_rpow_of_exponent_le hn1 h
  rw [Real.rpow_zero] at g9 g12 g14
  rw [Real.rpow_one] at g15
  -- `δ`, `ε`, `π`
  set δ := deltaP n with hδ
  have hδeq : δ = (n : ℝ) ^ (-(6 / 1000 : ℝ)) := deltaP_eq
  have hδ0 : 0 < δ := by rw [hδeq]; exact Real.rpow_pos_of_pos hn0 _
  set ε := 10 * δ with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 10 := g5.eps
  obtain ⟨hw1, hw2⟩ := epsCut_bounds hε0 hε1 g2
  have hpi : piP n = ε / l := rfl
  have hpi0 : 0 < piP n := by rw [hpi]; positivity
  have hpi1 : piP n ≤ 1 / 640 := by
    rw [hpi, div_le_iff₀ hl0]; linarith
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hnC : (n : ℝ) ≤ (n : ℝ) ^ C := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := hle _ _ hC1
  have hθ2 : ((n : ℝ) ^ (-(1 / 10) : ℝ)) ^ 2 = (n : ℝ) ^ (-(1 / 5) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have h45 : (n : ℝ) * (n : ℝ) ^ (-(1 / 5) : ℝ) = (n : ℝ) ^ (4 / 5 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]; norm_num
  have hinv : (n : ℝ) ^ (-1 : ℝ) = (n : ℝ)⁻¹ := Real.rpow_neg_one _
  refine ⟨⟨g1, g2, hε1, by linarith, by linarith, g5.star.mass, ?_⟩,
    ⟨by omega, by linarith, by linarith, hpi0.le, by linarith, ?_, ht0, ht1, ?_, by linarith, ?_, g7, ?_⟩,
    ?_, ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, g15⟩
  · -- cost
    have h1 : B - (2 * B + 3) = -(B + 3) := by ring
    rw [h1]
    set z := (n : ℝ) ^ (-(B + 3)) with hzdef
    have h2 : z ≤ (n : ℝ)⁻¹ := by rw [← hinv]; exact hle _ _ (by linarith)
    have h3 : (n : ℝ) ^ (B + 2) * z = (n : ℝ)⁻¹ := by
      rw [hzdef, ← Real.rpow_add hn0, ← hinv]; congr 1; ring
    have h4 : (j : ℝ) * (2 * (1 / (100 * (j + 1)))) ≤ 2 / 100 := by
      rw [show (j : ℝ) * (2 * (1 / (100 * (j + 1)))) = 2 / 100 * (j / (j + 1)) by field_simp]
      have : (j : ℝ) / (j + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have h5 : (n : ℝ)⁻¹ * (2 * j + 17) ≤ 1 / 100 := by
      rw [inv_mul_le_iff₀ hn0]; linarith
    have h6 : (j : ℝ) * z ≤ j * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h2 hj0
    calc z + 2 * (j * (2 * (1 / (100 * (j + 1))) + z) + 4 * (n : ℝ) ^ (B + 2) * (z + z))
        = z + 2 * (j * (2 * (1 / (100 * (j + 1))))) + 2 * (j * z) + 16 * ((n : ℝ) ^ (B + 2) * z) := by ring
      _ ≤ (n : ℝ)⁻¹ + 2 * (2 / 100) + 2 * (j * (n : ℝ)⁻¹) + 16 * (n : ℝ)⁻¹ := by rw [h3]; linarith
      _ ≤ 1 / 2 := by linarith
  · rw [hpi]
    have : ε / l * (4 / ε) = 4 / l := by field_simp
    rw [this, div_le_one hl0]; linarith
  · refine two_exp_le' ?_
    have h1 : t ^ 2 / (4 * (4 * (n : ℝ) ^ (-a))) = t ^ 2 / 32 * (n : ℝ) ^ a + t ^ 2 / 32 * (n : ℝ) ^ a := by
      rw [Real.rpow_neg hn0.le]
      have : (n : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      field_simp; norm_num
    rw [h1]; linarith
  · rw [div_le_iff₀ hε0]
    have h1 : (n : ℝ)⁻¹ ≤ δ := by rw [hδeq, ← hinv]; exact hle _ _ (by norm_num)
    have h2 : (n : ℝ) ^ (2 : ℝ) * (n : ℝ)⁻¹ = n := by
      rw [← hinv, ← Real.rpow_add hn0]; norm_num
    have h3 : (n : ℝ) ^ (2 : ℝ) * (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (2 : ℝ) * δ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [h2] at h3
    rw [hε]; linarith
  · exact pow_bound (by omega) (by push_cast; linarith)
  · -- `θ ≤ π^16`
    have h1 : piP n ^ 16 = (10 : ℝ) ^ 16 * (n : ℝ) ^ (-(96 / 1000) : ℝ) / l ^ 16 := by
      rw [hpi, div_pow, hε, mul_pow, hδeq, ← Real.rpow_natCast ((n : ℝ) ^ (-(6 / 1000 : ℝ))),
        ← Real.rpow_mul hn0.le]
      norm_num
    rw [h1, le_div_iff₀ (by positivity)]
    calc (n : ℝ) ^ (-(1 / 10) : ℝ) * l ^ 16 ≤ (n : ℝ) ^ (-(1 / 10) : ℝ) * (1 * (n : ℝ) ^ (4 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_left g10 (by positivity)
      _ = 1 * (n : ℝ) ^ (-(96 / 1000) : ℝ) := by
          rw [one_mul, one_mul, ← Real.rpow_add hn0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · refine two_exp_le' ?_
    have h1 : (n : ℝ) / 4 * ((n : ℝ) ^ (-(1 / 10) : ℝ)) ^ 2 / 128 = 1 / 512 * (n : ℝ) ^ (4 / 5 : ℝ) := by
      rw [hθ2, ← h45]; ring
    rw [h1]; linarith
  · rw [neg_mul]
    refine two_exp_le' ?_
    rw [hθ2]
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hxn : (n : ℝ) ≤ x := g15.trans hx
    have h1 : (n : ℝ) ^ (-C) ≤ 1 / 25600 * (n : ℝ) ^ (-(1 / 5) : ℝ) := (hle _ _ (by linarith)).trans g13
    have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
    have h3 : (n : ℝ) * (n : ℝ) ^ (-(1 / 5) : ℝ) ≤ x * (n : ℝ) ^ (-(1 / 5) : ℝ) :=
      mul_le_mul_of_nonneg_right hxn (by positivity)
    rw [h45] at h3
    linarith
  · rw [neg_mul]
    refine two_exp_le' ?_
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have h1 : 2 * (x * (n : ℝ) ^ (-(2 * B + 3))) ^ 2 / x = 2 * (x * (n : ℝ) ^ (-(2 * (2 * B + 3)))) := by
      have : ((n : ℝ) ^ (-(2 * B + 3))) ^ 2 = (n : ℝ) ^ (-(2 * (2 * B + 3))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
      rw [mul_pow, this]; field_simp
    rw [h1]
    have h2 : (n : ℝ) ^ (-C) ≤ (n : ℝ) ^ (-(2 * (2 * B + 3))) := hle _ _ (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hx0.le
    have h4 : (1 : ℝ) ≤ x * (n : ℝ) ^ (-(2 * (2 * B + 3))) := by
      calc (1 : ℝ) = (n : ℝ) ^ (2 * (2 * B + 3)) * (n : ℝ) ^ (-(2 * (2 * B + 3))) := by
            rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right (g16.trans hx) (by positivity)
    linarith
  · -- `L₀ ≤ n^C`
    refine le_trans ?_ hnC
    have h1 : (lenCut n : ℝ) < ε⁻¹ * l ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : ε⁻¹ ≤ 1 / 10 * (n : ℝ) ^ (6 / 1000 : ℝ) := by
      rw [hε, hδeq, mul_inv, Real.rpow_neg hn0.le, inv_inv]; norm_num
    have h3 : ε⁻¹ * l ^ 3 ≤ 1 / 10 * (n : ℝ) ^ (6 / 1000 : ℝ) * (1 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul h2 g17 (by positivity) (by positivity)
    have h4 : (n : ℝ) ^ (6 / 1000 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ n := by
      rw [← Real.rpow_add hn0]
      exact (hle _ 1 (by norm_num)).trans_eq (Real.rpow_one _)
    linarith
  · have h1 : ε⁻¹ * l ^ 3 ≤ (lenCut n : ℝ) := Nat.le_ceil _
    calc l ^ 2 = piP n * (ε⁻¹ * l ^ 3) := by rw [hpi]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hpi0.le
  · calc (n : ℝ) * 16 ≤ n * n := by nlinarith
      _ = (n : ℝ) ^ (2 : ℝ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ _ := hle _ _ (by linarith)
  · have h1 : 2 * (n + 1) ^ 3 * n ^ 2 ≤ n ^ 9 := by
      calc 2 * (n + 1) ^ 3 * n ^ 2 ≤ n * (n ^ 2) ^ 3 * n ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by nlinarith) 3))
        _ = n ^ 9 := by ring
    calc _ ≤ ((n ^ 9 : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (n : ℝ) ^ (9 : ℝ) := by
          rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; rfl
      _ ≤ _ := hle _ _ (by linarith)

end Combined.Proofs.Mk
