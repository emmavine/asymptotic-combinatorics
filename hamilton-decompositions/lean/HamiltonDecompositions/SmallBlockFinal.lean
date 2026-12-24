module

public import HamiltonDecompositions.SmallBlock

/-!
# `stepSmallBlock : StepSmallBlock`

The choice of the constants: `ε`; `σ`; the constant `C` of the typical profiles (`GaussIntegral`), then those of `RowHam`
and `CrossCollisions` for this `C`; `k₀`; and `n` large.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Filter
open OneFactorizations (regs)
open TwoFactorizations (bsize profiles Atypical cellM gaussW Ik)
open TwoFactorizations.Cell (lam gaussW_nonneg GoodM)
open TwoFactorizations.SmallBlk (As As_nonneg As_pow tendsto_As bsize_le_As ev_const_div pow_div_le target target_pos
  mkMain lam_le small_lin)
open HamiltonDecompositions.SmallBlk
open scoped Classical Topology

theorem rowP_nonneg {N k : ℕ} (hk : 3 ≤ k) : 0 ≤ rowP N k := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold rowP
  have : (0 : ℝ) ≤ k / (k - 1) := div_nonneg (by linarith) (by linarith)
  positivity

set_option maxHeartbeats 1000000 in
/-- **Proposition 5.1**, from the four factors of (5.2) and from the Gaussian estimate. -/
theorem stepSmallBlock : StepSmallBlock := by
  intro _ _ sparse gauss _ rowHam hdec hcross ε hε
  obtain ⟨hI, C, hat⟩ := gauss
  obtain ⟨C', hrow⟩ := rowHam C
  -- the final function of the common error `σ`
  set g : ℝ → ℝ := fun σ => (1 + σ) ^ 2 * ((1 + σ) ^ 2 * Real.exp (3 * σ) + σ) * Real.exp (2 * σ)
    - 2 * Real.exp (-σ) + 1 with hg
  have g0 : g 0 = 0 := by rw [hg]; norm_num
  have gc : Continuous g := by rw [hg]; fun_prop
  obtain ⟨σ, hσ, hgσ⟩ : ∃ σ > 0, g σ ≤ ε := by
    have h := (gc.tendsto 0).eventually_le_const (show g 0 < ε by rw [g0]; exact hε)
    obtain ⟨η, hη, h'⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨η / 2, by positivity, h' ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  obtain ⟨k1, hk1⟩ := exists_nat_ge (40 / σ)
  obtain ⟨k2, hcr⟩ := hcross C σ hσ
  refine ⟨k1 + k2 + 3, ?_⟩
  set C0 := max C 0 with hC0
  have hC00 : 0 ≤ C0 := le_max_right _ _
  set C1 := max C' 0 with hC1
  have hC10 : 0 ≤ C1 := le_max_right _ _
  have hexp : ∀ᶠ n in atTop, Real.exp (-As n) ≤ σ :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_As).eventually_le_const hσ
  filter_upwards [hI σ hσ, hat, sparse σ hσ, hrow, hdec C σ hσ, hcr, tendsto_As.eventually_ge_atTop 4,
    ev_const_div (2 * C0) hσ, ev_const_div (4 * C0) one_pos, ev_const_div 20480 hσ, ev_const_div (8 * C1) hσ,
    hexp, eventually_gt_atTop 0]
    with n hIn hatn hmk hrown hdecn hcrn ha4 e1 e2 e3 e4 e5 hn k hk0 hkb
  have hk3 : 3 ≤ k := by omega
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hkpos : (0 : ℝ) < k := by linarith
  have ha1 : 1 ≤ As n := by linarith
  have ha0 : 0 < As n := by linarith
  have hka : (k : ℝ) ≤ 2 * As n := by
    have h : (k : ℝ) ≤ 2 * (bsize n : ℝ) := by exact_mod_cast hkb
    linarith [bsize_le_As n]
  have hN0 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hk2a : (k : ℝ) ^ 2 ≤ 4 * As n ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hka 2
    linarith [show (2 * As n) ^ 2 = 4 * As n ^ 2 by ring]
  have hkN : 1000 * k ≤ 2 * n + 1 := by
    have h2 : (2000 : ℝ) * As n ≤ As n ^ 200 := by
      have h3 : As n ^ 11 ≤ As n ^ 200 := pow_le_pow_right₀ ha1 (by norm_num)
      have h4 := pow_le_pow_left₀ (by norm_num) ha4 10
      have h5 := mul_le_mul_of_nonneg_right h4 ha0.le
      have h6 : As n ^ 10 * As n = As n ^ 11 := by ring
      rw [h6] at h5
      norm_num at h5
      linarith
    rw [As_pow n] at h2
    have h3 : 1000 * (k : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast h3
  have hK : 100 * (2 * k + 1) ≤ 2 * n + 1 := by omega
  have hkn : k ≤ n := by omega
  -- the errors `δ` and `ρ`
  have h20 : As n ^ 20 = ((2 * n + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ) := by
    unfold TwoFactorizations.SmallBlk.As
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hneg : ((2 * n + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) = (As n ^ 20)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← h20]
  set δ := C0 * (As n ^ 20)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hinv : (As n ^ 20)⁻¹ ≤ (As n)⁻¹ := inv_anti₀ ha0 (le_self_pow₀ ha1 (by norm_num))
  have hinv3 : (As n ^ 20)⁻¹ ≤ (As n ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ ha1 (by norm_num))
  have hδ2 : δ ≤ 1 / 4 := by
    have h1 : δ ≤ C0 / As n := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv hC00
    have h2 : 4 * C0 / As n = 4 * (C0 / As n) := by ring
    linarith
  have hCd : C * ((2 * n + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ := by
    rw [hneg, hδ]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hkδ : (k : ℝ) ^ 2 * δ / 2 ≤ σ := by
    have h1 : (k : ℝ) ^ 2 * δ ≤ 4 * As n ^ 2 * (C0 * (As n ^ 3)⁻¹) :=
      mul_le_mul hk2a (mul_le_mul_of_nonneg_left hinv3 hC00) hδ0 (by positivity)
    have h2 : 4 * As n ^ 2 * (C0 * (As n ^ 3)⁻¹) = 2 * (2 * C0 / As n) := by
      rw [show As n ^ 3 = As n ^ 2 * As n by ring, mul_inv]; field_simp; ring
    linarith
  set ρ := C1 * k * (As n ^ 20)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hkρ : 2 * k * ρ ≤ σ := by
    have h1 : (k : ℝ) ^ 2 * (C1 * (As n ^ 20)⁻¹) ≤ 4 * As n ^ 2 * (C1 * (As n ^ 3)⁻¹) :=
      mul_le_mul hk2a (mul_le_mul_of_nonneg_left hinv3 hC10) (by positivity) (by positivity)
    have h2 : 2 * (4 * As n ^ 2 * (C1 * (As n ^ 3)⁻¹)) = 8 * C1 / As n := by field_simp; ring
    have h3 : 2 * (k : ℝ) * ρ = 2 * ((k : ℝ) ^ 2 * (C1 * (As n ^ 20)⁻¹)) := by rw [hρ]; ring
    linarith
  -- the large `k`
  have hkσ : 40 / σ ≤ k := by
    have h2 : (k1 : ℝ) + k2 + 3 ≤ k := by exact_mod_cast hk0
    have h3 : (0 : ℝ) ≤ k2 := Nat.cast_nonneg _
    linarith
  have h40 : 40 ≤ σ * k := by rwa [div_le_iff₀ hσ, mul_comm] at hkσ
  have hlim : 1 / (8 * (2 * (k : ℝ) - 1)) ≤ σ := small_lin hk' hσ h40
  have h2k : 2 / (k : ℝ) ≤ σ := by rw [div_le_iff₀ hkpos]; linarith
  have her : 2 * (k : ℝ) * TwoFactorizations.SmallDeg.er (2 * n + 1) k ≤ σ := by
    unfold TwoFactorizations.SmallDeg.er
    rw [mul_div_assoc']
    have h1 : 2 * (k : ℝ) * (61 * (2 * k + 1) ^ 2) ≤ 6100 * As n ^ 3 := by
      have h2 : (2 * (k : ℝ) + 1) ^ 2 ≤ (5 * As n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 := mul_le_mul (show 2 * (k : ℝ) ≤ 4 * As n by linarith)
        (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 61 by norm_num)) (by positivity) (by positivity)
      exact h3.trans_eq (by ring)
    refine (div_le_div_of_nonneg_right h1 hN0.le).trans ?_
    refine (pow_div_le (n := n) (p := 3) (c := 6100) (by norm_num) ha1 (by norm_num)).trans (le_trans ?_ e3)
    exact div_le_div_of_nonneg_right (by norm_num) ha0.le
  -- the bound for the typical profiles
  set y : ℝ := Real.exp (-(k : ℝ) ^ 2 + k + 1 / 4) with hy
  set x : ℝ := (1 + ρ) * rowP (2 * n + 1) k with hx
  have hx0 : 0 ≤ x := mul_nonneg (by linarith) (rowP_nonneg hk3)
  set B : ℝ := (1 + σ) ^ 2 * y * x ^ (2 * k) * (√(bas k) ^ (k ^ 2) * Real.exp (k ^ 2 * δ / 2)) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  set T : ℝ := Real.exp (-(((2 * n + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ))) with hT
  have hrows : ∀ A ∈ profiles (2 * n + 1) k, ¬Atypical C A → ∀ i,
      cellPr A (RowHC i) ≤ x * cellPr A (RowAcyc A i) := by
    intro A hA htA i
    have h := (abs_le.1 (hrown k hk3 hkb A hA htA i)).2
    rw [hneg] at h
    have h0 : 0 ≤ rowP (2 * n + 1) k * cellPr A (RowAcyc A i) := mul_nonneg (rowP_nonneg hk3) (cellPr_nonneg _ _)
    have h1 : C' * k * (As n ^ 20)⁻¹ ≤ ρ := by
      rw [hρ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hkpos.le) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    rw [hx]
    linarith
  have htyp : ∀ A ∈ profiles (2 * n + 1) k, ¬Atypical C A →
      cellPr A (fun τ => τ ∈ GoodM A ∧ ERow τ ∧ ECol τ) ≤ B := by
    intro A hA htA
    have h1 := goodH_le (A := A) hx0 hσ.le (Real.exp_pos _).le (hrows A hA htA)
      (hrows (trA A) (profiles_tr hA) (atypical_tr htA)) (hdecn k hk3 hkb A hA htA) (hcrn k (by omega) hkb A hA htA)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have htA' := htA
    unfold TwoFactorizations.Atypical at htA'
    simp only [not_or] at htA'
    obtain ⟨t1, t2, _, _⟩ := htA'
    refine acyc_le hk3 (by omega) hδ0 hδ2 (fun i j => ?_) (fun i j => ?_)
    · have := le_of_not_gt fun h => t1 ⟨i, j, h⟩
      exact this.trans (mul_le_mul_of_nonneg_right hCd (by positivity))
    · have := le_of_not_gt fun h => t2 ⟨i, j, h⟩
      refine this.trans (mul_le_mul_of_nonneg_right hCd ?_)
      have : (0 : ℝ) < 2 * k - 1 := by linarith
      positivity
  -- the product of the four factors
  have hq0 := qn_pos (N := 2 * n + 1) (by omega)
  have hmain : (B + T) * (qn (2 * n + 1) ^ k * Real.exp (lam k)) ≤ (1 + σ) ^ 2 * Real.exp (3 * σ) + σ := by
    rw [add_mul]
    refine add_le_add ?_ ?_
    · have h1 := factors_le (N := 2 * n + 1) hk3 (by omega)
      have h2 : (1 + ρ) ^ (2 * k) ≤ Real.exp σ := by
        have := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp ρ) (2 * k)
        rw [← Real.exp_nat_mul] at this
        rw [add_comm]
        refine this.trans (Real.exp_le_exp.2 ?_)
        push_cast; exact hkρ
      have e : B * (qn (2 * n + 1) ^ k * Real.exp (lam k)) = (1 + σ) ^ 2 * ((1 + ρ) ^ (2 * k) *
          Real.exp (k ^ 2 * δ / 2) * (y * rowP (2 * n + 1) k ^ (2 * k) * √(bas k) ^ (k ^ 2) * qn (2 * n + 1) ^ k *
            Real.exp (lam k))) := by
        rw [hB, hx, mul_pow]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h3 : Real.exp (3 * σ) = Real.exp σ * Real.exp σ * Real.exp σ := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h3]
      refine mul_le_mul (mul_le_mul h2 (Real.exp_le_exp.2 hkδ) (Real.exp_pos _).le (Real.exp_pos _).le)
        (h1.trans (Real.exp_le_exp.2 h2k)) ?_ (by positivity)
      have := rowP_nonneg (N := 2 * n + 1) hk3
      positivity
    · refine le_trans ?_ e5
      have h1 : qn (2 * n + 1) ^ k ≤ Real.exp (400 * As n ^ 2) := by
        have h2 : qn (2 * n + 1) ≤ Real.exp (200 * As n) := by
          refine (qn_le (by omega)).trans ?_
          rw [← As_pow n, show 200 * As n = ((200 : ℕ) : ℝ) * As n by norm_num, Real.exp_nat_mul]
          refine pow_le_pow_left₀ ha0.le ?_ 200
          linarith [Real.add_one_le_exp (As n)]
        have h3 := pow_le_pow_left₀ hq0.le h2 k
        rw [← Real.exp_nat_mul] at h3
        refine h3.trans (Real.exp_le_exp.2 ?_)
        calc (k : ℝ) * (200 * As n) ≤ 2 * As n * (200 * As n) := mul_le_mul_of_nonneg_right hka (by positivity)
          _ = 400 * As n ^ 2 := by ring
      have h2 : Real.exp (lam k) ≤ Real.exp (4 * As n ^ 2) := Real.exp_le_exp.2 ((lam_le hk3).trans hk2a)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← h20]
      have h3 : 405 * As n ^ 2 ≤ As n ^ 20 := by
        have h7 : As n ^ 10 ≤ As n ^ 18 := pow_le_pow_right₀ ha1 (by norm_num)
        have h8 := pow_le_pow_left₀ (by norm_num) ha4 10
        have h5 : (405 : ℝ) ≤ As n ^ 18 := by linarith [show (4 : ℝ) ^ 10 = 1048576 by norm_num]
        have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (As n))
        rwa [← pow_add] at h6
      have h4 : As n ≤ As n ^ 2 := le_self_pow₀ ha1 (by norm_num)
      linarith
  -- assembly
  have hIk : Ik (2 * n + 1) k ≤ (1 + σ) * target (2 * n + 1) k := by
    have h := hIn k hk3 hkb
    change |Ik (2 * n + 1) k / target (2 * n + 1) k - 1| ≤ σ at h
    have h' := (abs_le.1 h).2
    have ht := target_pos (N := 2 * n + 1) (by omega) hk3
    rw [← div_le_iff₀ ht]
    linarith
  have hIk0 : 0 ≤ Ik (2 * n + 1) k := sum_nonneg fun A _ => gaussW_nonneg A
  have hM : ((regs (2 * n + 1) (2 * k)).card : ℝ) ≤ (1 + σ) * mkMain (2 * n + 1) k := hmk k (by omega) hkb
  have htw := twinH_le (N := 2 * n + 1) (k := k) (C := C) (T := T) hB0 htyp (by
    have := hatn k hk3 hkb
    convert this)
  have hsecond := ratio_le hk3 hn hσ hB0 (Real.exp_pos _).le hK her hlim hmain hIk0 hIk (Nat.cast_nonneg _) hM htw
  have hfirst : Real.exp (-σ) ≤ ((facts (2 * n + 1) k).card : ℝ) / Xk n k := by
    have f1 := (SmallDeg.facts_bounds hK k le_rfl).1
    have f2 := (SmallDeg.mean_bounds hK (le_refl k)).2
    have hA : (0 : ℝ) < (hams (2 * n + 1)).card := card_twoFactors_pos hn
    have f3 := (SmallDeg.mean_bounds hK (le_refl k)).1
    have hX0 : 0 < Xk n k := lt_of_lt_of_le (by positivity) f3
    rw [le_div_iff₀ hX0]
    refine (mul_le_mul_of_nonneg_left f2 (Real.exp_pos _).le).trans (le_trans ?_ f1)
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have her' : 2 * (k : ℝ) * SmallDeg.er (2 * n + 1) k ≤ σ := her
    linarith
  rw [emu_eq hkn]
  refine le_trans ?_ hgσ
  simp only [hg]
  linarith

end HamiltonDecompositions
