module

public import Decomp.Sector.Asymp

@[expose] public section

/-!
# Numerical conditions for the placement, for large `n`
-/

namespace Decomp.Place

open Filter Topology Decomp.Sector

noncomputable section

/-- The exponent for the number of candidates at a vertex. -/
def candE (b : ℕ) (F c₁ : ℝ) : ℝ := c₁ + 1 + (F + 1) * b ^ 2

/-- The exponent of all dependencies. -/
def readE (b : ℕ) (F c₁ : ℝ) : ℝ := 2 * candE b F c₁ + F + 8

lemma candE_nonneg (b : ℕ) {F c₁ : ℝ} (hF : 0 ≤ F) (hc : 0 ≤ c₁) : 0 ≤ candE b F c₁ := by unfold candE; positivity

lemma readE_nonneg (b : ℕ) {F c₁ : ℝ} (hF : 0 ≤ F) (hc : 0 ≤ c₁) : 0 ≤ readE b F c₁ := by
  have := candE_nonneg b hF hc; unfold readE; positivity

/-- The numerical conditions. -/
structure Num (b : ℕ) (a F c₀ c₁ : ℝ) (n : ℕ) : Prop where
  n4 : 4 ≤ n
  bn : b ≤ n
  load : 8 * (b : ℝ) ^ 2 * (n : ℝ) ^ (-c₀) ≤ 1
  pair : 4 * (b : ℝ) ^ 2 * (n : ℝ) ^ (-a) ≤ 1
  six : 6 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-a / 2)
  four : 4 * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-a / 4)
  tail : ∀ k : ℕ, (2 : ℝ) ^ k ≤ (n : ℝ) ^ (a / 100) →
    8 * ((2 : ℝ) ^ k) ^ 2 * (2 * (b + 2 * b ^ 2 + 1) * ((1 + (n : ℝ) ^ (a / 32)) * (1 + b * (n : ℝ) ^ (a / 32)) + 1) * (n : ℝ) ^ (-a)) /
      ((n : ℝ) ^ (-a / 4) / 2) ^ 2 ≤ Real.exp (-1)
  good : ∀ k : ℕ, (2 : ℝ) ^ k ≤ (n : ℝ) ^ (a / 100) →
    (n : ℝ) ^ readE b F c₁ * Real.exp (1 - (n : ℝ) ^ (a / 32)) * ((n : ℝ) ^ readE b F c₁) ^ 2 ^ k ≤ 1
  half : (n : ℝ) ^ (a / 200) ≤ (n : ℝ) ^ (a / 100) / 2

theorem num_ev (b : ℕ) {a F c₀ c₁ : ℝ} (ha : 0 < a) (hc₀ : 0 < c₀) (hF : 0 ≤ F) (hc₁ : 0 ≤ c₁) : ∀ᶠ n : ℕ in atTop, Num b a F c₀ c₁ n := by
  set E := readE b F c₁ with hE
  have E0 : 0 ≤ E := readE_nonneg b hF hc₁
  have lg : ∀ᶠ n : ℕ in atTop, Real.log n ≤ (n : ℝ) ^ (a / 200) :=
    (((isLittleO_log_rpow_atTop (show 0 < a / 200 by positivity)).bound one_pos).natCast_atTop).mono fun n hn => by
      have h1 := le_abs_self (Real.log n)
      have h2 : |(n : ℝ) ^ (a / 200)| = (n : ℝ) ^ (a / 200) := abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      simp only [Real.norm_eq_abs, one_mul] at hn
      linarith
  set K : ℝ := 8 * (2 * (b + 2 * b ^ 2 + 1) * (2 * (1 + b) * 2 + 1)) * 4 with hK
  have K0 : 0 ≤ K := by positivity
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop b, ev_pow (8 * (b : ℝ) ^ 2) (show -c₀ < 0 by linarith), ev_pow (4 * (b : ℝ) ^ 2) (show -a < 0 by linarith),
    ev_pow 6 (show -a < -a / 2 by linarith), ev_pow 4 (show -a < -a / 4 by linarith), ev_pow (K * Real.exp 1) (show -a / 5 < 0 by linarith),
    ev_pow (2 * E + 1) (show a / 100 + a / 200 < a / 32 by linarith), ev_pow 2 (show a / 200 < a / 100 by linarith), lg] with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have n1 : 1 ≤ n := by omega
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have r0 : (0 : ℝ) < n := by linarith
  have pp : ∀ x : ℝ, 0 < (n : ℝ) ^ x := fun x => rpow_pos n1 x
  rw [Real.rpow_zero] at h3 h4 h7
  refine ⟨h1, h2, h3, h4, h5, h6, fun k hk => ?_, fun k hk => ?_, by linarith⟩
  · set g := (n : ℝ) ^ (a / 32) with hg
    have g1 : 1 ≤ g := Real.one_le_rpow r1 (by positivity)
    have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have e1 : (1 + g) * (1 + b * g) + 1 ≤ (2 * (1 + b) * 2 + 1) * g ^ 2 := by
      have x1 : 1 + g ≤ 2 * g := by linarith
      have x2 : 1 + b * g ≤ (1 + b) * g := by nlinarith
      have x3 : (1 + g) * (1 + b * g) ≤ 2 * g * ((1 + b) * g) := mul_le_mul x1 x2 (by positivity) (by positivity)
      nlinarith [mul_nonneg b0 (sq_nonneg g)]
    have e2 : ((2 : ℝ) ^ k) ^ 2 ≤ (n : ℝ) ^ (a / 50) := by
      refine (pow_le_pow_left₀ (by positivity) hk 2).trans (le_of_eq ?_)
      rw [rpow_pow]; congr 1; push_cast; ring
    have e3 : g ^ 2 = (n : ℝ) ^ (a / 16) := by rw [hg, rpow_pow]; congr 1; push_cast; ring
    have e4 : ((n : ℝ) ^ (-a / 4) / 2) ^ 2 = (n : ℝ) ^ (-a / 2) / 4 := by
      rw [div_pow, rpow_pow]; congr 1
      · congr 1; push_cast; ring
      · norm_num
    rw [e4, div_le_iff₀ (by have := pp (-a / 2); positivity)]
    calc _ ≤ 8 * (n : ℝ) ^ (a / 50) * (2 * (b + 2 * b ^ 2 + 1) * ((2 * (1 + b) * 2 + 1) * (n : ℝ) ^ (a / 16)) * (n : ℝ) ^ (-a)) := by
          rw [← e3]; have := (pp (-a)).le; gcongr
      _ = K / 4 * (n : ℝ) ^ (a / 50 + a / 16 + -a) := by rw [← rpow_mul_rpow n1, ← rpow_mul_rpow n1, hK]; ring
      _ ≤ K / 4 * (n : ℝ) ^ (-a / 5 + -a / 2) := mul_le_mul_of_nonneg_left (rpow_mono n1 (by linarith)) (by positivity)
      _ = (K * Real.exp 1 * (n : ℝ) ^ (-a / 5)) * (Real.exp (-1) * ((n : ℝ) ^ (-a / 2) / 4)) := by
          rw [← rpow_mul_rpow n1, Real.exp_neg]; field_simp
      _ ≤ 1 * (Real.exp (-1) * ((n : ℝ) ^ (-a / 2) / 4)) := mul_le_mul_of_nonneg_right h7 (by have := pp (-a / 2); positivity)
      _ = _ := one_mul _
  · have e1 : (n : ℝ) ^ E = Real.exp (E * Real.log n) := by rw [mul_comm, ← Real.rpow_def_of_pos r0]
    rw [e1, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    push_cast
    have q1 : (1 : ℝ) ≤ (n : ℝ) ^ (a / 100) := Real.one_le_rpow r1 (by positivity)
    have q2 : (1 : ℝ) ≤ (n : ℝ) ^ (a / 200) := Real.one_le_rpow r1 (by positivity)
    have l0 : 0 ≤ Real.log n := Real.log_nonneg r1
    have f1 : (n : ℝ) ^ (a / 100 + a / 200) = (n : ℝ) ^ (a / 100) * (n : ℝ) ^ (a / 200) := (rpow_mul_rpow n1 _ _).symm
    rw [f1] at h8
    set u := (n : ℝ) ^ (a / 100)
    set v := (n : ℝ) ^ (a / 200)
    have f2 : 1 ≤ u * v := one_le_mul_of_one_le_of_one_le q1 q2
    have f3 : (1 + (2 : ℝ) ^ k) * (E * Real.log n) ≤ 2 * u * (E * v) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h10 E0) (mul_nonneg E0 l0) (by linarith)
    nlinarith

end

end Decomp.Place
