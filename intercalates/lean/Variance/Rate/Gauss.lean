module

public import Variance.Rate.Steps
public import LatinSeq.Gauss.Main

@[expose] public section

/-!
# `GaussRate`

The proof of `LatinSeq.Gauss.gaussUpper` with its explicit error `exp(322/a) + exp(-a^20) - 1 = O(1/a)`.
-/

namespace Variance.Rate

open Finset Equiv MeasureTheory Filter LatinSeq LatinSeq.Gauss
open OneFactorizations.GaussEstimate (Mat tp per Gc rho Regime hh det_Tm hh_pos Aex Aex_near)
open LatinSeq.Counting (As)
open scoped Classical Nat Topology

set_option maxRecDepth 20000

noncomputable section

/-- `exp(322/a) + exp(-a^20) ≤ 1 + 650/a`. -/
theorem gauss_err {a : ℝ} (ha : 1000 ≤ a) : Real.exp (322 / a) + Real.exp (-(a ^ 20)) ≤ 1 + 650 / a := by
  have a0 : 0 < a := by linarith
  have h0 : 0 ≤ 322 / a := by positivity
  have h1 : 322 / a ≤ 1 := by rw [div_le_one a0]; linarith
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := 322 / a) (by rw [abs_of_nonneg h0]; exact h1))).2
  rw [abs_of_nonneg h0] at h2
  have h3 : Real.exp (-(a ^ 20)) ≤ 1 / a := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ a0 ?_
    have h4 : a ≤ a ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [Real.add_one_le_exp (a ^ 20)]
  have e : 650 / a = 2 * (322 / a) + 6 * (1 / a) := by ring
  have : 0 ≤ 1 / a := by positivity
  rw [e]; linarith

theorem gaussRate : GaussRate := by
  refine ⟨650, ?_⟩
  filter_upwards [regimeN, tendsto_aH.eventually_ge_atTop 1000, eventually_gt_atTop 0] with n R hbig hn k k3 kb
  have hAs : aH n = As n := rfl
  set ε : ℝ := 650 / As n with hε
  have hi : Real.exp (322 / aN n) + Real.exp (-(aN n ^ 20)) ≤ 1 + ε := by
    refine (gauss_err (hbig.trans (aH_le_aN n))).trans (add_le_add le_rfl ?_)
    rw [hε, ← hAs]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (aH_le_aN n)
  have R' := R k k3 kb
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have G0 := OneFactorizations.GaussEstimate.Gc_pos R'
  set a := aN n
  have φ0 : 0 < phi0 n m := lt_of_lt_of_le (Real.exp_pos _) (phi0_ge R' hn)
  have B0 : 0 ≤ phi0 n m * Real.exp (1 / a) + Real.exp (-(3 / 2 * a ^ 20)) := by positivity
  have M := master R' (fun _ _ => True) B0 fun y _ hy => Wtab_near R' hn hy
  have S := sum_gaussW_eq (n := n) (k := m + 1) hn (by omega) fun _ _ => True
  simp only [if_true] at S
  have K0 : 0 ≤ Kc n (m + 1) := by unfold Kc; positivity
  have small := exp_small R' hn
  have x3 := exp321 R'
  have key : (phi0 n m * Real.exp (1 / a) + Real.exp (-(3 / 2 * a ^ 20))) * Real.exp (321 / a) +
      Real.exp (-(3 / 2 * a ^ 20)) ≤ phi0 n m * (1 + ε) := by
    have e1 : Real.exp (1 / a) * Real.exp (321 / a) = Real.exp (322 / a) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(3 / 2 * a ^ 20)) * Real.exp (321 / a) + Real.exp (-(3 / 2 * a ^ 20)) ≤
        phi0 n m * Real.exp (-(a ^ 20)) := by
      have h1 : Real.exp (-(3 / 2 * a ^ 20)) * Real.exp (321 / a) ≤ Real.exp (-(3 / 2 * a ^ 20)) * 3 :=
        mul_le_mul_of_nonneg_left x3 (Real.exp_nonneg _)
      have h2 : 4 * Real.exp (-(5 / 4 * a ^ 20) - 20) ≤ Real.exp (-(a ^ 20)) := by
        have h3 : (4 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
        refine (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : 0 ≤ a ^ 20 := by positivity
        linarith
      have h4 := mul_le_mul_of_nonneg_left h2 φ0.le
      linarith
    calc _ = phi0 n m * (Real.exp (1 / a) * Real.exp (321 / a)) +
          (Real.exp (-(3 / 2 * a ^ 20)) * Real.exp (321 / a) + Real.exp (-(3 / 2 * a ^ 20))) := by ring
      _ ≤ phi0 n m * Real.exp (322 / a) + phi0 n m * Real.exp (-(a ^ 20)) := by rw [e1]; linarith
      _ = phi0 n m * (Real.exp (322 / a) + Real.exp (-(a ^ 20))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi φ0.le
  have fin := mul_le_mul_of_nonneg_left (M.trans (mul_le_mul_of_nonneg_left key G0.le)) K0
  unfold Ik
  rw [S, ← const_eq (by have := R'.k3; omega) hn]
  refine fin.trans_eq ?_
  ring

end

end Variance.Rate
