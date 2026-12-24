module

public import DenseHost.Inclusion.Mean

@[expose] public section

/-!
Proposition 8.1 from the weak form of Lemma 7.3: `section8_of_weak : Section7aWeak → Section8`.
-/

namespace DenseHost

open Finset Matrix Filter OneFactorizations OneFactorizations.Sequential DenseHost.Switch DenseHost.Motifs
open scoped Classical Topology

noncomputable section

/-- **Proposition 8.1**, from the weak form of Lemma 7.3. -/
theorem section8_of_weak (h7 : Section7aWeak) : Section8 := by
  intro L c₀ hc δ hδ hδ'
  obtain ⟨ω', hω, C, hC, j₀, n₀, h⟩ := mean_core h7 L c₀ hc δ hδ hδ'
  refine ⟨ω' / 2, by positivity, fun K => ?_⟩
  set M : ℕ := Fintype.card (Motif L) with hM
  set j₁ : ℕ := ⌈(max K 1) ^ (2 / ω')⌉₊ with hj₁
  refine ⟨max 1 (2 ^ M * Real.exp (M * C)), max (max j₀ j₁) 1, n₀, fun n hn g G hG j hj hjg => ?_⟩
  have hjj₀ : j₀ ≤ j := (le_max_left _ _).trans ((le_max_left _ _).trans hj)
  have hjj₁ : j₁ ≤ j := (le_max_right _ _).trans ((le_max_left _ _).trans hj)
  have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj1
  have hjr1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hC1 : (1 : ℝ) ≤ max 1 (2 ^ M * Real.exp (M * C)) := le_max_left _ _
  unfold Enu
  rcases Nat.eq_zero_or_pos (factors G j).card with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, div_zero]; linarith
  have h0r : (0 : ℝ) < (factors G j).card := by exact_mod_cast h0
  rw [div_le_iff₀ h0r]
  rcases hjg.lt_or_eq with hlt | heq
  swap
  · subst heq
    have hGr : G ∈ regs (2 * n) j := isRegular_iff.1 hG.regular
    rw [factors_top hGr]
    simp only [sum_singleton, card_singleton, Nat.cast_one, mul_one, Dev_top, mul_zero, Real.exp_zero]
    exact hC1
  set σ : ℝ := (j : ℝ) ^ (1 + ω') with hσ
  have hσ0 : 0 ≤ σ := Real.rpow_nonneg hjr.le _
  have hKσ : K * (j : ℝ) ^ (1 + ω' / 2) ≤ σ := by
    have h1 : max K 1 ≤ (j : ℝ) ^ (ω' / 2) := by
      have h2 : (max K 1) ^ (2 / ω') ≤ (j : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hjj₁)
      have h3 := Real.rpow_le_rpow (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _) h2
        (show 0 ≤ ω' / 2 by positivity)
      rw [← Real.rpow_mul (le_trans zero_le_one (le_max_right _ _)), show 2 / ω' * (ω' / 2) = 1 by field_simp,
        Real.rpow_one] at h3
      exact h3
    have e : σ = (j : ℝ) ^ (ω' / 2) * (j : ℝ) ^ (1 + ω' / 2) := by
      rw [hσ, ← Real.rpow_add hjr]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h1) (Real.rpow_nonneg hjr.le _)
  set ε : ℝ := C * (j : ℝ) ^ (-(1 + 2 * ω')) with hε
  have hexp := exp_dev (factors G j) (fun F : Motif L => fun H => Tm F.1.2 j H) (fun F => tref F.1.2 G g j)
    (ε := ε) hσ0 (fun cf hcf u hu F => h n hn g G hG j hjj₀ hlt cf hcf u hu.1 hu.2 F)
  have h1 : ∑ H ∈ factors G j, Real.exp (K * (j : ℝ) ^ (1 + ω' / 2) * Dev L G g j H) ≤
      ∑ H ∈ factors G j, Real.exp (σ * ∑ F : Motif L, |Tm F.1.2 j H - tref F.1.2 G g j|) := by
    refine sum_le_sum fun H _ => Real.exp_le_exp.2 ?_
    exact mul_le_mul_of_nonneg_right hKσ (sum_nonneg fun _ _ => abs_nonneg _)
  refine h1.trans (hexp.trans ?_)
  have h2 : (M : ℝ) * ε * σ ≤ M * C := by
    have h3 : ε * σ ≤ C := by
      rw [hε, hσ, mul_assoc, ← Real.rpow_add hjr]
      exact mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos hjr1 (by linarith))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  rw [← hM]
  have h4 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) h0r.le
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  have h5 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 ^ M * Real.exp (M * C))) h0r.le
  exact le_trans (le_of_eq (by ring)) h5

end

end DenseHost
