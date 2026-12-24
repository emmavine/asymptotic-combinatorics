module

public import OneFactorizations.Steps

@[expose] public section

/-!
# The entropy inequality and the restriction of `Q` to a shorter prefix
-/

namespace OneFactorizations.Entropy

open Finset Equiv OneFactorizations
open scoped Classical

noncomputable section

variable {N k m l : ℕ}

/-- `E_* log g ≤ K + log M` whenever `E_Q g ≤ M` and `g > 0` on the support of `P_*`. -/
theorem Epre_log_le (h : k + m = N - 1) (hne : (facts N (N - 1)).Nonempty)
    (g : (Fin k → Perm (Fin N)) → ℝ) (hg : ∀ σ, 0 ≤ g σ) (hpos : ∀ σ, 0 < pStar σ → 0 < g σ)
    {M : ℝ} (hM : ∑ σ : Fin k → Perm (Fin N), qW σ * g σ ≤ M) :
    Epre N k (fun σ => Real.log (g σ)) ≤ Kent N k + Real.log M := by
  have hs := sum_pStar (N := N) h hne
  have hM0 : 0 < M := by
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin k → Perm (Fin N), 0 < pStar σ := by
      by_contra hc
      push Not at hc
      have : ∑ σ : Fin k → Perm (Fin N), pStar σ ≤ 0 := sum_nonpos fun σ _ => hc σ
      linarith
    have hq := (qW_pos_of_pStar_pos hσ).2
    refine lt_of_lt_of_le (mul_pos hq (hpos σ hσ)) (le_trans ?_ hM)
    exact single_le_sum (f := fun σ => qW σ * g σ)
      (fun τ _ => mul_nonneg (qW_nonneg τ) (hg τ)) (mem_univ σ)
  have key : ∀ σ : Fin k → Perm (Fin N),
      pStar σ * Real.log (g σ) - pStar σ * Real.log (pStar σ / qW σ) - pStar σ * Real.log M ≤
        qW σ * g σ / M - pStar σ := by
    intro σ
    rcases (pStar_nonneg σ).lt_or_eq with hp | hp
    swap
    · rw [← hp]
      simp only [zero_mul, sub_zero]
      exact div_nonneg (mul_nonneg (qW_nonneg σ) (hg σ)) hM0.le
    have hq := (qW_pos_of_pStar_pos hp).2
    have hgs := hpos σ hp
    have hy : 0 < qW σ * g σ / (M * pStar σ) := div_pos (mul_pos hq hgs) (mul_pos hM0 hp)
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) hp.le
    have e1 : Real.log (qW σ * g σ / (M * pStar σ)) =
        Real.log (g σ) - Real.log (pStar σ / qW σ) - Real.log M := by
      rw [Real.log_div (mul_pos hq hgs).ne' (mul_pos hM0 hp).ne', Real.log_mul hq.ne' hgs.ne',
        Real.log_mul hM0.ne' hp.ne', Real.log_div hp.ne' hq.ne']
      ring
    have e2 : pStar σ * (qW σ * g σ / (M * pStar σ) - 1) = qW σ * g σ / M - pStar σ := by
      have := hp.ne'
      have := hM0.ne'
      field_simp
    rw [e1, e2] at hl
    linarith
  have := sum_le_sum fun σ (_ : σ ∈ univ) => key σ
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, hs, ← sum_div] at this
  have h1 : (∑ σ : Fin k → Perm (Fin N), qW σ * g σ) / M ≤ 1 := (div_le_one hM0).2 hM
  unfold Epre Kent
  linarith

theorem sum_snoc (f : (Fin (k + 1) → Perm (Fin N)) → ℝ) :
    ∑ σ, f σ = ∑ σ : Fin k → Perm (Fin N), ∑ x : Perm (Fin N),
      f (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) := by
  rw [← (Fin.snocEquiv fun _ => Perm (Fin N)).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

theorem sum_qW_snoc_le (σ : Fin k → Perm (Fin N)) :
    ∑ x, qW (Fin.snoc (α := fun _ => Perm (Fin N)) σ x) ≤ qW σ := by
  simp only [qW_snoc]
  rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_right (qW_nonneg σ) mul_inv_le_one

/-- Forgetting the colours after the first `l` ones can only increase the `Q`-average. -/
theorem sum_qW_restrict_le (h : (Fin l → Perm (Fin N)) → ℝ) (hh : ∀ τ, 0 ≤ h τ) :
    ∀ d (hle : l ≤ l + d),
      ∑ σ : Fin (l + d) → Perm (Fin N), qW σ * h (fun i => σ (Fin.castLE hle i)) ≤
        ∑ τ : Fin l → Perm (Fin N), qW τ * h τ := by
  intro d
  induction d with
  | zero =>
    intro hle
    exact le_of_eq (sum_congr rfl fun σ _ => rfl)
  | succ d ih =>
    intro hle
    have hle' : l ≤ l + d := by omega
    refine le_trans ?_ (ih hle')
    change (∑ σ : Fin (l + d + 1) → Perm (Fin N), qW σ * h (fun i => σ (Fin.castLE hle i))) ≤ _
    rw [sum_snoc]
    refine sum_le_sum fun σ _ => ?_
    have e : ∀ x : Perm (Fin N), (fun i => Fin.snoc (α := fun _ => Perm (Fin N)) σ x
        (Fin.castLE hle i)) = fun i => σ (Fin.castLE hle' i) := by
      intro x
      funext i
      have : (Fin.castLE hle i : Fin (l + d + 1)) = (Fin.castLE hle' i).castSucc := by
        ext; simp
      rw [this, Fin.snoc_castSucc]
    simp only [e]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_qW_snoc_le σ) (hh _)

theorem sum_qW_prefix_le (h : (Fin l → Perm (Fin N)) → ℝ) (hh : ∀ τ, 0 ≤ h τ) (hle : l ≤ k) :
    ∑ σ : Fin k → Perm (Fin N), qW σ * h (fun i => σ (Fin.castLE hle i)) ≤
      ∑ τ : Fin l → Perm (Fin N), qW τ * h τ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact sum_qW_restrict_le h hh d hle

end

end OneFactorizations.Entropy
