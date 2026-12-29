module

public import Decomp.Prob.Space

@[expose] public section

/-!
# Moments of functions of independent variables

* `moment_le`: if the influence `W` of `F` satisfies `E W ^ m ≤ B ^ m` for the powers of two `m = 2 ^ j`, `j ≤ k`, then
  `E |F - E F| ^ (2 m) ≤ (4 m² B) ^ m` for `m = 2 ^ k`.
* `moment_indicators`: weighted sums of dependent indicators, with an exceptional event.
* `tail_indicators`: the same with Markov's inequality.
-/

noncomputable section

namespace Decomp.Prob

open Finset Function ArcMarginals

variable {P : FinProd}

/-! ### Elementary inequalities -/

lemma young_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) : (m + 1) * (x * y ^ m) ≤ x ^ (m + 1) + m * y ^ (m + 1) := by
  rcases hy.eq_or_lt with rfl | hy
  · rcases m with _ | m
    · simp
    · simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]; positivity
  · have h := one_add_mul_le_pow (a := x / y - 1) (by linarith [div_nonneg hx hy.le]) (m + 1)
    rw [add_sub_cancel, div_pow, le_div_iff₀ (by positivity)] at h
    have h1 : (1 + ((m + 1 : ℕ) : ℝ) * (x / y - 1)) * y ^ (m + 1) = (m + 1) * (x * y ^ m) - m * y ^ (m + 1) := by
      push_cast
      field_simp
      ring
    linarith

lemma abs_pow_sub_sq_le (s t : ℝ) (m : ℕ) :
    (|s| ^ (m + 1) - |t| ^ (m + 1)) ^ 2 ≤ (m + 1) ^ 2 * ((s - t) ^ 2 * (|s| ^ (2 * m) + |t| ^ (2 * m))) := by
  have h1 : |(|s| ^ (m + 1) - |t| ^ (m + 1))| ≤ |(|s| - |t|)| * (m + 1 : ℕ) * max |(|s|)| |(|t|)| ^ m := by
    simpa using abs_pow_sub_pow_le (|s|) (|t|) (m + 1)
  rw [abs_abs, abs_abs] at h1
  have h2 : |(|s| - |t|)| ≤ |s - t| := abs_abs_sub_abs_le s t
  have h3 : (max |s| |t| ^ m) ^ 2 ≤ |s| ^ (2 * m) + |t| ^ (2 * m) := by
    rw [← pow_mul, mul_comm m 2]
    rcases max_choice |s| |t| with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  rw [← sq_abs]
  calc |(|s| ^ (m + 1) - |t| ^ (m + 1))| ^ 2 ≤ (|s - t| * (m + 1 : ℕ) * max |s| |t| ^ m) ^ 2 := by
        refine pow_le_pow_left₀ (abs_nonneg _) (h1.trans ?_) 2
        gcongr
    _ = (m + 1) ^ 2 * ((s - t) ^ 2 * (max |s| |t| ^ m) ^ 2) := by rw [mul_pow, mul_pow, sq_abs]; push_cast; ring
    _ ≤ _ := by gcongr

/-! ### The recursion -/

/-- The influence of a power of `|F|` is controlled by the influence of `F`. -/
lemma influence_pow (F : P.Outcome → ℝ) (m : ℕ) :
    P.expect (influence fun ω => |F ω| ^ (m + 1)) ≤ 2 * (m + 1) ^ 2 * P.expect fun ω => influence F ω * |F ω| ^ (2 * m) := by
  have h1 (i : P.ι) : P.expect (fun ω => ∑ b, P.p i b * (|F ω| ^ (m + 1) - |F (update ω i b)| ^ (m + 1)) ^ 2) ≤
      2 * (m + 1) ^ 2 * P.expect fun ω => ∑ b, P.p i b * ((F ω - F (update ω i b)) ^ 2 * |F ω| ^ (2 * m)) := by
    rw [← expect_replace (fun ω η => (|F ω| ^ (m + 1) - |F η| ^ (m + 1)) ^ 2) i,
      ← expect_replace (fun ω η => (F ω - F η) ^ 2 * |F ω| ^ (2 * m)) i]
    have h2 := expect_sw {i} fun ω : (double P).Outcome => (F (mix ∅ ω) - F (mix {i} ω)) ^ 2 * |F (mix ∅ ω)| ^ (2 * m)
    have h3 (ω : (double P).Outcome) : mix {i} (sw {i} ω) = mix ∅ ω := by
      have := mix_insert_sw_single (T := ∅) (i := i) (notMem_empty i) ω
      simpa using this
    simp only [mix_sw, h3] at h2
    have h4 : (double P).expect (fun ω => (|F (mix ∅ ω)| ^ (m + 1) - |F (mix {i} ω)| ^ (m + 1)) ^ 2) ≤
        (double P).expect fun ω => (m + 1) ^ 2 * ((F (mix ∅ ω) - F (mix {i} ω)) ^ 2 * |F (mix ∅ ω)| ^ (2 * m) +
          (F (mix {i} ω) - F (mix ∅ ω)) ^ 2 * |F (mix {i} ω)| ^ (2 * m)) := by
      refine ExpectTools.expect_mono'' _ fun ω => (abs_pow_sub_sq_le _ _ m).trans_eq ?_
      ring
    rw [ExpectTools.expect_const_mul'', expect_add, h2] at h4
    linarith
  have h5 (ω : P.Outcome) : influence F ω * |F ω| ^ (2 * m) = ∑ i, ∑ b, P.p i b * ((F ω - F (update ω i b)) ^ 2 * |F ω| ^ (2 * m)) := by
    unfold influence
    simp only [sum_mul, mul_assoc]
  rw [P.expect_congr h5, expect_sum, mul_sum]
  have h6 : P.expect (influence fun ω => |F ω| ^ (m + 1)) =
      ∑ i, P.expect fun ω => ∑ b, P.p i b * (|F ω| ^ (m + 1) - |F (update ω i b)| ^ (m + 1)) ^ 2 := by
    unfold influence; exact expect_sum P _ _
  rw [h6]
  exact sum_le_sum fun i _ => h1 i

lemma influence_sub_const (F : P.Outcome → ℝ) (c : ℝ) : (influence fun ω => F ω - c) = influence F := by
  funext ω; unfold influence; simp only [sub_sub_sub_cancel_right]

/-- One step: from the moment of order `m + 1` to the moment of order `2 (m + 1)`. -/
lemma moment_step (Z : P.Outcome → ℝ) (m : ℕ) {B : ℝ} (hB : 0 < B)
    (hW : P.expect (fun ω => influence Z ω ^ (m + 1)) ≤ B ^ (m + 1))
    (h : P.expect (fun ω => |Z ω| ^ (m + 1)) ^ 2 ≤ ((m + 1) ^ 2 * B) ^ (m + 1)) :
    P.expect (fun ω => |Z ω| ^ (2 * (m + 1))) ≤ (4 * (m + 1) ^ 2 * B) ^ (m + 1) := by
  set A := P.expect (fun ω => |Z ω| ^ (2 * (m + 1))) with hA
  set T : ℝ := 4 * (m + 1) ^ 2 * B with hT
  have hT0 : 0 < T := by positivity
  have h1 := efron_stein fun ω => |Z ω| ^ (m + 1)
  have h2 : P.expect (fun ω => (|Z ω| ^ (m + 1)) ^ 2) = A := P.expect_congr fun ω => by rw [← pow_mul, mul_comm (m + 1) 2]
  rw [h2] at h1
  have h3 := influence_pow Z m
  have h4 : P.expect (fun ω => influence Z ω * |Z ω| ^ (2 * m)) ≤ B * T ^ m / (m + 1) + m * B / ((m + 1) * T) * A := by
    have h5 : ∀ ω, influence Z ω * |Z ω| ^ (2 * m) ≤
        T ^ m / ((m + 1) * B ^ m) * influence Z ω ^ (m + 1) + m * B / ((m + 1) * T) * |Z ω| ^ (2 * (m + 1)) := by
      intro ω
      have h6 := young_pow (div_nonneg (influence_nonneg Z ω) hB.le) (div_nonneg (pow_nonneg (abs_nonneg (Z ω)) 2) hT0.le) m
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ B * T ^ m / (m + 1))
      rw [pow_mul, pow_mul]
      have e1 : B * T ^ m / (m + 1) * ((m + 1) * (influence Z ω / B * (|Z ω| ^ 2 / T) ^ m)) = influence Z ω * (|Z ω| ^ 2) ^ m := by
        rw [div_pow]; field_simp
      have e2 : B * T ^ m / (m + 1) * ((influence Z ω / B) ^ (m + 1) + m * (|Z ω| ^ 2 / T) ^ (m + 1)) =
          T ^ m / ((m + 1) * B ^ m) * influence Z ω ^ (m + 1) + m * B / ((m + 1) * T) * (|Z ω| ^ 2) ^ (m + 1) := by
        rw [div_pow, div_pow, pow_succ B, pow_succ T]; field_simp
      rwa [e1, e2] at h7
    refine (ExpectTools.expect_mono'' P h5).trans ?_
    rw [expect_add, ExpectTools.expect_const_mul'', ExpectTools.expect_const_mul'']
    refine add_le_add ?_ le_rfl
    refine (mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq ?_
    rw [pow_succ B]; field_simp
  have hA0 : 0 ≤ A := expect_nonneg P fun ω => by positivity
  have h8 : A ≤ ((m + 1) ^ 2 * B) ^ (m + 1) + (m + 1) ^ 2 * (B * T ^ m / (m + 1) + m * B / ((m + 1) * T) * A) := by
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (m + 1) ^ 2)
    linarith
  have e3 : ((m + 1) ^ 2 * B) ^ (m + 1) = T ^ (m + 1) / 4 ^ (m + 1) := by
    rw [hT, eq_div_iff (by positivity), ← mul_pow]; ring
  have e4 : ((m : ℝ) + 1) ^ 2 * (B * T ^ m / (m + 1)) = T ^ (m + 1) / (4 * (m + 1)) := by
    rw [pow_succ T, hT]; field_simp
  have e5 : ((m : ℝ) + 1) ^ 2 * (m * B / ((m + 1) * T) * A) = m / (4 * (m + 1)) * A := by
    rw [hT]; field_simp
  rw [mul_add, e3, e4, e5] at h8
  have h9 : (m : ℝ) / (4 * (m + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h10 : (m : ℝ) / (4 * (m + 1)) * A ≤ 1 / 4 * A := mul_le_mul_of_nonneg_right h9 hA0
  have hTm : 0 < T ^ (m + 1) := by positivity
  have h11 : T ^ (m + 1) / 4 ^ (m + 1) ≤ T ^ (m + 1) / 4 := by
    refine div_le_div_of_nonneg_left hTm.le (by norm_num) ?_
    calc (4 : ℝ) = 4 ^ 1 := (pow_one _).symm
      _ ≤ 4 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h12 : T ^ (m + 1) / (4 * (m + 1)) ≤ T ^ (m + 1) / 4 := by
    refine div_le_div_of_nonneg_left hTm.le (by norm_num) ?_
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  linarith

/-- **Moments.** Here `m = 2 ^ k`, and the order of the moment is `q = 2 m`: the bound is `(q² B) ^ (q / 2)`. -/
theorem moment_le (F : P.Outcome → ℝ) {B : ℝ} (hB : 0 < B) (k : ℕ)
    (hW : ∀ j ≤ k, P.expect (fun ω => influence F ω ^ 2 ^ j) ≤ B ^ 2 ^ j) :
    P.expect (fun ω => |F ω - P.expect F| ^ (2 * 2 ^ k)) ≤ (4 * (2 ^ k) ^ 2 * B) ^ 2 ^ k := by
  set Z : P.Outcome → ℝ := fun ω => F ω - P.expect F with hZ
  have hI : influence Z = influence F := influence_sub_const F _
  have hZ0 : P.expect Z = 0 := by rw [hZ, expect_sub, P.expect_const, sub_self]
  induction k with
  | zero =>
    have h1 := efron_stein Z
    have h2 := hW 0 le_rfl
    rw [hZ0, hI] at h1
    simp only [pow_zero, pow_one, mul_one, one_pow, sq_abs] at h2 ⊢
    have h3 : P.expect (influence F) ≤ B := h2
    have h4 : 0 ≤ P.expect (influence F) := expect_nonneg P (influence_nonneg F)
    linarith
  | succ k ih =>
    have h1 := ih fun j hj => hW j (hj.trans (Nat.le_succ k))
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (k + 1) = m + 1 := ⟨2 ^ (k + 1) - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
    have hm' : (2 : ℝ) ^ (k + 1) = m + 1 := by exact_mod_cast hm
    rw [hm, hm']
    refine moment_step Z m hB (by rw [hI, ← hm]; exact hW _ le_rfl) ?_
    have hq : 2 * 2 ^ k = m + 1 := by rw [← hm, pow_succ, mul_comm]
    rw [hq] at h1
    have h2 : (4 * ((2 : ℝ) ^ k) ^ 2 * B) = (m + 1) ^ 2 * B := by rw [← hm', pow_succ]; ring
    rw [h2] at h1
    have h0 : 0 ≤ P.expect fun ω => |Z ω| ^ (m + 1) := expect_nonneg P fun ω => by positivity
    calc _ ≤ (((m + 1 : ℝ) ^ 2 * B) ^ 2 ^ k) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = _ := by rw [← pow_mul, mul_comm (2 ^ k) 2, hq]

end Decomp.Prob
