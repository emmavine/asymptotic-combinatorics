module

public import HamRows.Trace.SqExp
public import HamRows.Trace.Lip

/-!
# Lemma 5.2 (b) of the article (`StepTraceExp`)
-/

@[expose] public section

namespace HamRows.Trc

open Finset Equiv Intercalates

theorem stepTraceExp : StepTraceExp := by
  intro TM C₁ C0
  obtain ⟨C, n₁, T⟩ := TM C₁ C0
  obtain ⟨K, K0, n₂, S⟩ := sg_traces
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = K * (1 + C₁ ^ 2) := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  have V1 : K ≤ V := by rw [hV]; nlinarith [mul_pos K0 (pow_pos C0 2)]
  have V2 : K * C₁ ^ 2 ≤ V := by rw [hV]; linarith
  refine ⟨1 / (32 * V), by positivity, 2 * Real.exp (C ^ 2 / (8 * V)), max (max n₁ n₂) 1, fun n hn h hh ht sp => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 1 ≤ n := (le_max_right _ _).trans hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn3
  have n0 : (0 : ℝ) < n := by linarith
  have ne : (matchings (hostG h)).Nonempty := matchings_nonempty (isHost_of_rect hh) (by omega)
  obtain ⟨t2, t3, -⟩ := T n hn1 h hh ht sp
  obtain ⟨s2, s3⟩ := S n hn2 h hh ht
  have s3 := s3 C₁ C0 sp
  -- the two factors
  have f2 : ex (hostG h) (fun σ => Real.exp (1 / (16 * V * (n : ℝ) ^ 3) * Tr 2 h σ ^ 2)) ≤ 2 * Real.exp (C ^ 2 / (8 * V)) := by
    refine sg_sq ne (V := V * (n : ℝ) ^ 3) (by positivity) (Variance.Mean.sg_mono s2 (mul_le_mul_of_nonneg_right V1 (by positivity)))
      (by positivity) (le_of_eq (by field_simp)) ?_
    have a : ex (hostG h) (Tr 2 h) ^ 2 ≤ (C * n) ^ 2 := sq_le_sq' (abs_le.1 t2).1 (abs_le.1 t2).2
    have b : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ n1 (by norm_num)
    calc 2 * (1 / (16 * V * (n : ℝ) ^ 3)) * ex (hostG h) (Tr 2 h) ^ 2 ≤ 2 * (1 / (16 * V * (n : ℝ) ^ 3)) * (C ^ 2 * (n : ℝ) ^ 3) := by
          refine mul_le_mul_of_nonneg_left (a.trans ?_) (by positivity)
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left b (sq_nonneg _)
      _ = _ := by field_simp; ring
  have f3 : ex (hostG h) (fun σ => Real.exp (1 / (16 * V * (n : ℝ) ^ 4) * Tr 3 h σ ^ 2)) ≤ 2 * Real.exp (C ^ 2 / (8 * V)) := by
    refine sg_sq ne (V := V * (n : ℝ) ^ 4) (by positivity) (Variance.Mean.sg_mono s3 (mul_le_mul_of_nonneg_right V2 (by positivity)))
      (by positivity) (le_of_eq (by field_simp)) ?_
    have a : ex (hostG h) (Tr 3 h) ^ 2 ≤ (C * (n : ℝ) ^ 2) ^ 2 := sq_le_sq' (abs_le.1 t3).1 (abs_le.1 t3).2
    calc 2 * (1 / (16 * V * (n : ℝ) ^ 4)) * ex (hostG h) (Tr 3 h) ^ 2 ≤ 2 * (1 / (16 * V * (n : ℝ) ^ 4)) * (C * (n : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by field_simp; ring
  have pt : ∀ σ ∈ matchings (hostG h), Real.exp (1 / (32 * V) * Tr 2 h σ ^ 2 / (n : ℝ) ^ 3 + 1 / (32 * V) * Tr 3 h σ ^ 2 / (n : ℝ) ^ 4) ≤
      1 / 2 * Real.exp (1 / (16 * V * (n : ℝ) ^ 3) * Tr 2 h σ ^ 2) + 1 / 2 * Real.exp (1 / (16 * V * (n : ℝ) ^ 4) * Tr 3 h σ ^ 2) := by
    intro σ _
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (32 * V) * Tr 2 h σ ^ 2 / (n : ℝ) ^ 3 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / (32 * V) * Tr 3 h σ ^ 2 / (n : ℝ) ^ 4 := ⟨_, rfl⟩
    have ex' : 1 / (16 * V * (n : ℝ) ^ 3) * Tr 2 h σ ^ 2 = x + x := by rw [hx]; field_simp; ring
    have ey' : 1 / (16 * V * (n : ℝ) ^ 4) * Tr 3 h σ ^ 2 = y + y := by rw [hy]; field_simp; ring
    rw [ex', ey', ← hx, ← hy, Real.exp_add, Real.exp_add, Real.exp_add]
    nlinarith [sq_nonneg (Real.exp x - Real.exp y)]
  refine (ex_mono pt).trans ?_
  rw [ex_add, ex_const_mul, ex_const_mul]
  linarith

/-- **Lemma 5.2 (b)**, without hypothesis. -/
theorem traceExp : TraceExp := stepTraceExp traceMoments

end HamRows.Trc
