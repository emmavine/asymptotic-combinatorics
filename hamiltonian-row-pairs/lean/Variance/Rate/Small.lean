module

public import Variance.Rate.Steps
public import LatinSeq.SmallBlock.Main

@[expose] public section

/-!
# `StepSmallBlock`, the concentration for `b` rows with an error `O(1/a)`, `a = n^(1/200)`

The proof of `LatinSeq.SmallBlock.stepSmallBlock` with a common error `σ = S / a`; Stirling's formula with the error
`1/(12 m)` (Robbins).
-/

namespace Variance.Rate

open Finset Equiv Filter LatinSeq LatinSeq.Counting LatinSeq.SmallBlock
open scoped Classical Topology

noncomputable section

variable {n k : ℕ}

/-- Stirling's formula with an explicit error. -/
theorem stirling_rate {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ (1 + 1 / m) * (Real.sqrt (2 * Real.pi * m) * (m / Real.exp 1) ^ m) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  set u : ℕ → ℝ := fun j => Real.log (Stirling.stirlingSeq (j + 1)) - 1 / (12 * ((j : ℝ) + 1)) with hu
  have mono : Monotone u := by
    refine monotone_nat_of_le_succ fun j => ?_
    have h := Stirling.log_stirlingSeq_sdiff_le (j + 1)
    simp only [hu]
    push_cast at h ⊢
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have e : 1 / (12 * ((j : ℝ) + 1) * ((j : ℝ) + 1 + 1)) = 1 / (12 * ((j : ℝ) + 1)) - 1 / (12 * ((j : ℝ) + 1 + 1)) := by
      field_simp; ring
    rw [e] at h
    linarith
  have lim : Tendsto u atTop (𝓝 (Real.log (Real.sqrt Real.pi) - 0)) := by
    have h1 := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).log hpi.ne'
    have h2 : Tendsto (fun j : ℕ => 1 / (12 * ((j : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 12)
      rw [mul_zero] at this
      refine this.congr fun j => ?_
      have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      field_simp
    exact h1.sub h2
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have le := mono.ge_of_tendsto lim j
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have mc : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  simp only [hu, sub_zero] at le
  have sp : 0 < Stirling.stirlingSeq (j + 1) := Stirling.stirlingSeq'_pos j
  set t : ℝ := 1 / (12 * ((j : ℝ) + 1)) with ht
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]; linarith
  have hs : Stirling.stirlingSeq (j + 1) ≤ (1 + 1 / ((j : ℝ) + 1)) * Real.sqrt Real.pi := by
    have h1 : Stirling.stirlingSeq (j + 1) ≤ Real.exp t * Real.sqrt Real.pi := by
      rw [← Real.log_le_log_iff sp (by positivity), Real.log_mul (Real.exp_pos _).ne' hpi.ne', Real.log_exp]
      linarith
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hpi.le)
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := t) (by rw [abs_of_nonneg t0]; exact t1))).2
    rw [abs_of_nonneg t0] at h2
    have e : 1 / ((j : ℝ) + 1) = 12 * t := by rw [ht]; field_simp
    rw [e]; linarith
  rw [← mc] at hs
  have hm0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by rw [mc]; linarith
  have hp : 0 < Real.sqrt (2 * ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) := by positivity
  unfold Stirling.stirlingSeq at hs
  rw [div_le_iff₀ hp] at hs
  refine hs.trans_eq ?_
  rw [show 2 * Real.pi * ((j + 1 : ℕ) : ℝ) = Real.pi * (2 * ((j + 1 : ℕ) : ℝ)) by ring, Real.sqrt_mul Real.pi_pos.le]
  ring

/-- `gaussMain · sparseMain ≤ (1 + σ) (n!)^{2k} D_k e^{-(k-1)²/2}` for `σ ≥ 1/n`. -/
theorem main_rate {σ : ℝ} (hσ : 0 < σ) (hn : 0 < n) (hσn : 1 / (n : ℝ) ≤ σ) (k : ℕ) (hk : 3 ≤ k) :
    gaussMain n k * sparseMain n k ≤
      (1 + σ) * (n.factorial : ℝ) ^ (2 * k) * (Dk k * Real.exp (-(((k : ℝ) - 1) ^ 2 / 2))) := by
  have h : ∀ m ≥ n, (m.factorial : ℝ) ≤ (1 + σ) * (Real.sqrt (2 * Real.pi * m) * (m / Real.exp 1) ^ m) := by
    intro m hm
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have nm : (n : ℝ) ≤ m := by exact_mod_cast hm
    refine (stirling_rate (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact add_le_add le_rfl ((one_div_le_one_div_of_le n0 nm).trans hσn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hD := Dk_pos hk
  have hf := factorial_pos' k
  have h1 := h (n * k) (Nat.le_mul_of_pos_right n (by omega))
  have h2 := Stirling.le_factorial_stirling n
  have hA : 0 < Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have h3 := pow_le_pow_left₀ hA.le h2 (2 * k)
  -- the powers of `2 π n`
  have hx : (0 : ℝ) < 2 * Real.pi * n := by positivity
  have p1 : (2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) - 1 / 2) * (k : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.sqrt (2 * Real.pi * ((n * k : ℕ) : ℝ)) = Real.sqrt (2 * Real.pi * n) ^ (2 * k) := by
    rw [pow_mul, Real.sq_sqrt hx.le]
    push_cast
    rw [← mul_assoc, Real.sqrt_mul hx.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have e1 : (2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) - 1 / 2) * (2 * Real.pi * (n : ℝ)) ^ (1 / 2 : ℝ)
        = (2 * Real.pi * n) ^ k := by
      rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_natCast]
    have e2 : (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hk0]; norm_num
    calc _ = ((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) - 1 / 2) * (2 * Real.pi * (n : ℝ)) ^ (1 / 2 : ℝ)) *
          ((k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [e1, e2, mul_one]
  have p2 : ((n : ℝ) / (Real.exp 1 * k)) ^ (n * k) * (((n * k : ℕ) : ℝ) / Real.exp 1) ^ (n * k)
      = (((n : ℝ) / Real.exp 1) ^ n) ^ (2 * k) := by
    rw [← mul_pow, ← pow_mul]
    have : (n : ℝ) / (Real.exp 1 * k) * (((n * k : ℕ) : ℝ) / Real.exp 1) = ((n : ℝ) / Real.exp 1) ^ 2 := by
      push_cast; field_simp
    rw [this, ← pow_mul]
    congr 1; ring
  have e : gaussMain n k * sparseMain n k = ((n : ℝ) / (Real.exp 1 * k)) ^ (n * k) *
      ((2 * Real.pi * (n : ℝ)) ^ ((k : ℝ) - 1 / 2) * (k : ℝ) ^ (-(1 / 2 : ℝ))) * ((n * k).factorial : ℝ) *
        (Dk k * Real.exp (-(((k : ℝ) - 1) ^ 2 / 2))) := by
    unfold gaussMain sparseMain Dk
    have hf' : (k.factorial : ℝ) ^ (2 * n) ≠ 0 := by positivity
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + σ by linarith))
  rw [mul_pow, ← p1, ← p2]
  ring

/-- The function of the common error. -/
theorem final_le {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (1 + σ) ^ 2 * ((1 + σ) * Real.exp σ + σ) * Real.exp σ * Real.exp σ - 2 * Real.exp (-σ) + 1 ≤ 253 * σ := by
  have e1 : Real.exp σ ≤ 1 + 2 * σ := by
    have h := (abs_le.1 (Real.abs_exp_sub_one_le (x := σ) (by rw [abs_of_nonneg h0]; exact h1))).2
    rw [abs_of_nonneg h0] at h; linarith
  have e2 : 1 - σ ≤ Real.exp (-σ) := by linarith [Real.add_one_le_exp (-σ)]
  have s2 : σ ^ 2 ≤ σ := by rw [sq]; exact mul_le_of_le_one_left h0 h1
  have a1 : (1 + σ) ^ 2 ≤ 1 + 3 * σ := by nlinarith
  have a2 : (1 + σ) * Real.exp σ + σ ≤ 1 + 6 * σ := by
    have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1 + σ by linarith)
    nlinarith
  have a3 : (1 + σ) ^ 2 * ((1 + σ) * Real.exp σ + σ) ≤ 1 + 27 * σ := by
    refine (mul_le_mul a1 a2 (by positivity) (by positivity)).trans ?_
    nlinarith
  have a4 : Real.exp σ * Real.exp σ ≤ 1 + 8 * σ := by
    refine (mul_le_mul e1 e1 (Real.exp_pos _).le (by positivity)).trans ?_
    nlinarith
  have a5 : (1 + σ) ^ 2 * ((1 + σ) * Real.exp σ + σ) * Real.exp σ * Real.exp σ ≤ 1 + 251 * σ := by
    rw [mul_assoc]
    refine (mul_le_mul a3 a4 (by positivity) (by positivity)).trans ?_
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in
-- one long assembly of explicit estimates
theorem stepSmallBlock : StepSmallBlock := by
  rintro ⟨Cg, gauss⟩ tail ⟨Cs, sparse⟩
  obtain ⟨C, hat⟩ := tail
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set S : ℝ := max Cg (max Cs (8 * C' + 1000)) with hS'
  have S1 : 1000 ≤ S := le_trans (by linarith) ((le_max_right Cs _).trans (le_max_right Cg _))
  refine ⟨253 * S, ?_⟩
  filter_upwards [gauss, hat, sparse, tendsto_As.eventually_ge_atTop (max 4 S), tendsto_bsize.eventually_ge_atTop 3,
    ev_const_div (2 * C') one_pos, ev_pow_le 1000 (p := 5) (by norm_num), eventually_gt_atTop 0]
    with n hIn0 hatn hmk0 hAS hb3 e4 h1000 hn
  have ha4 : 4 ≤ As n := (le_max_left _ _).trans hAS
  have ha1000 : 1000 ≤ As n := S1.trans ((le_max_right _ _).trans hAS)
  have ha1 : 1 ≤ As n := by linarith
  have ha0 : 0 < As n := by linarith
  set σ : ℝ := S / As n with hσdef
  have hσ : 0 < σ := div_pos (by linarith) ha0
  have hσ1 : σ ≤ 1 := by rw [hσdef, div_le_one ha0]; exact (le_max_right _ _).trans hAS
  have le : ∀ c ≤ S, c / As n ≤ σ := fun c hc => div_le_div_of_nonneg_right hc ha0.le
  have hIn : ∀ k, 3 ≤ k → k ≤ 2 * bsize n → Ik n k ≤ (1 + σ) * gaussMain n k := fun k h1 h2 =>
    (hIn0 k h1 h2).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le Cg (le_max_left _ _))) (gaussMain_pos hn h1).le)
  have hmk : ∀ k, 1 ≤ k → k ≤ 2 * bsize n → ((regs n k).card : ℝ) ≤ (1 + σ) * sparseMain n k := fun k h1 h2 =>
    (hmk0 k h1 h2).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (le Cs ((le_max_left _ _).trans (le_max_right _ _)))) (sparseMain_pos n k).le)
  have an : As n ≤ n := by
    rw [← As_pow n]
    conv_lhs => rw [← pow_one (As n)]
    exact pow_le_pow_right₀ ha1 (by norm_num)
  have one_σ : 1 / As n ≤ σ := le 1 (by linarith)
  have hmain := main_rate (n := n) hσ hn ((one_div_le_one_div_of_le ha0 an).trans one_σ)
  have e1 : (8 * C' + 1000) / As n ≤ σ := le _ ((le_max_right _ _).trans (le_max_right _ _))
  have e2 : ∀ k ≤ 2 * bsize n, (k : ℝ) * er n (2 * bsize n) ≤ σ / 2 := by
    intro k hk
    refine (mul_er_le hn hk ha1).trans ((pow_div_le (by positivity) ha1 (by norm_num)).trans ?_)
    have h := le 216 (by linarith)
    have e : 9 * ((2 : ℕ) : ℝ) ^ 2 * (((2 : ℕ) : ℝ) + 1) / As n = 216 / As n / 2 := by push_cast; ring
    rw [e]; linarith
  have e5 : Real.exp (-As n) ≤ σ := by
    refine le_trans ?_ one_σ
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ ha0 (by linarith [Real.add_one_le_exp (As n)])
  have big : As n - 1 ≤ bsize n := by
    have := Nat.lt_floor_add_one (As n)
    have h : (As n) < (bsize n : ℝ) + 1 := this
    linarith
  rw [mul_div_assoc]
  change _ ≤ 253 * σ
  obtain ⟨k, hkk⟩ : ∃ k, k = bsize n := ⟨_, rfl⟩
  rw [← hkk] at big hb3 ⊢
  have hkb : k ≤ 2 * bsize n := by omega
  have hk0 : 3 ≤ k := hb3
  have hk3 : 3 ≤ k := hk0
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hka : (k : ℝ) ≤ 2 * As n := by
    have h : (k : ℝ) ≤ 2 * (bsize n : ℝ) := by exact_mod_cast hkb
    linarith [bsize_le_As n]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk2a : (k : ℝ) ^ 2 ≤ 4 * As n ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hka 2
    linarith [show (2 * As n) ^ 2 = 4 * As n ^ 2 by ring]
  have hk3a : (k : ℝ) ^ 3 ≤ 8 * As n ^ 3 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hka 3
    linarith [show (2 * As n) ^ 3 = 8 * As n ^ 3 by ring]
  have ha3 : As n ≤ As n ^ 3 := le_self_pow₀ ha1 (by norm_num)
  have ha23 : As n ^ 2 ≤ As n ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha35 : As n ^ 3 ≤ As n ^ 5 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha15 : As n ≤ As n ^ 5 := le_self_pow₀ ha1 (by norm_num)
  have h16 : 16 * (k : ℝ) * (k ^ 2 + 1) ≤ n := by
    have e : 16 * (k : ℝ) * (k ^ 2 + 1) = 16 * k ^ 3 + 16 * k := by ring
    rw [e]
    linarith
  set δ := C' * (As n ^ 20)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hinv : (As n ^ 20)⁻¹ ≤ (As n)⁻¹ := inv_anti₀ ha0 (le_self_pow₀ ha1 (by norm_num))
  have hδ2 : δ ≤ 1 / 2 := by
    have h1 : δ ≤ C' / As n := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv hC'0
    have h2 : 2 * C' / As n = 2 * (C' / As n) := by ring
    linarith
  have hCd : C * (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← As_pow_twenty, hδ]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hK : 8 * (2 * bsize n + 1) ≤ n := by
    have h1 : (8 : ℝ) * (2 * (bsize n : ℝ) + 1) ≤ n := by linarith [bsize_le_As n]
    exact_mod_cast h1
  have hkn : k ≤ n := by omega
  -- the error terms
  have herr : errT n k δ ≤ σ := by
    refine le_trans ?_ e1
    have a1 : (k : ℝ) ^ 2 * (2 * δ) ≤ 8 * C' / As n := by
      have h1 : (k : ℝ) ^ 2 * (2 * δ) ≤ 4 * As n ^ 2 * (2 * (C' * (As n ^ 3)⁻¹)) := by
        refine mul_le_mul hk2a ?_ (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ ha1 (by norm_num))) hC'0
      refine h1.trans_eq ?_
      field_simp
      ring
    have a2 : (k : ℝ) ^ 2 * (8 * k * (k ^ 2 + 1) / n + 4 * (k : ℝ) ^ 3 / n) ≤ 1000 / As n := by
      refine le_trans ?_ (pow_div_le (n := n) (p := 5) (c := 1000) (by norm_num) ha1 (by norm_num))
      rw [← add_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h1 : 8 * k * (k ^ 2 + 1) + 4 * (k : ℝ) ^ 3 ≤ 180 * As n ^ 3 := by
        have e : 8 * k * (k ^ 2 + 1) + 4 * (k : ℝ) ^ 3 = 12 * k ^ 3 + 8 * k := by ring
        rw [e]
        linarith
      have h2 := mul_le_mul hk2a h1 (by positivity) (by positivity)
      refine h2.trans ?_
      have e : 4 * As n ^ 2 * (180 * As n ^ 3) = 720 * As n ^ 5 := by ring
      rw [e]
      have : (0 : ℝ) ≤ As n ^ 5 := by positivity
      linarith
    unfold errT
    have e : (8 * C' + 1000) / As n = 8 * C' / As n + 1000 / As n := by ring
    rw [e, add_assoc (2 * δ), mul_add]
    exact add_le_add a1 a2
  set ρ := er n (2 * bsize n) with hρ
  have her : 2 * (k : ℝ) * ρ ≤ σ := by
    have := e2 k hkb
    linarith
  have htail : Real.exp ((k : ℝ) ^ 2 / 2 - (n : ℝ) ^ (1 / 10 : ℝ)) ≤ σ := by
    refine le_trans (Real.exp_le_exp.2 ?_) e5
    rw [← As_pow_twenty]
    have h1 : 4 * As n ^ 2 ≤ As n ^ 20 := by
      have h5 : (4 : ℝ) ≤ As n ^ 18 := ha4.trans (le_self_pow₀ ha1 (by norm_num))
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (As n))
      rwa [← pow_add] at h6
    have h2 : As n ≤ As n ^ 2 := le_self_pow₀ ha1 (by norm_num)
    linarith
  -- assembly
  set A : ℝ := (n.factorial : ℝ) with hAdef
  have hA : 0 < A := factorial_pos' n
  set low : ℝ := A ^ k * Real.exp (-((k : ℝ) * (k - 1) / 2) - k * ρ) with hlow
  have hlow0 : 0 < low := by positivity
  have hX : low ≤ Xk n k := (Xk_bounds hK hkb).1
  have hX0 : 0 < Xk n k := lt_of_lt_of_le hlow0 hX
  have hfirst : Real.exp (-σ) ≤ ((facts n k).card : ℝ) / Xk n k :=
    le_trans (Real.exp_le_exp.2 (neg_le_neg her)) (facts_div_Xk hK hkb).1
  have hG := gaussMain_pos hn hk3
  have hS := sparseMain_pos n k
  have hM : ((regs n k).card : ℝ) ≤ (1 + σ) * sparseMain n k := hmk k (by omega) hkb
  have htw := (twin_le (n := n) (k := k) (C := C) (δ := δ) (by omega) h16 hδ0 hδ2 hCd).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hIn k hk3 hkb) (Real.exp_pos _).le) (hatn k hk3 hkb))
  set X2 : ℝ := (1 + σ) * Real.exp (-((k : ℝ) ^ 2 / 2) + errT n k δ) + Real.exp (-((n : ℝ) ^ (1 / 10 : ℝ))) with hX2
  have hX20 : 0 ≤ X2 := by positivity
  have htw' : ((twin n k).card : ℝ) ≤ X2 * gaussMain n k := htw.trans_eq (by rw [hX2]; ring)
  have hnum : ((twin n k).card : ℝ) * (regs n k).card ≤ (1 + σ) ^ 2 * X2 * (A ^ (2 * k) *
      (Dk k * Real.exp (-(((k : ℝ) - 1) ^ 2 / 2)))) := by
    have h2 := mul_le_mul htw' hM (Nat.cast_nonneg _) (mul_nonneg hX20 hG.le)
    have h3 := mul_le_mul_of_nonneg_left (hmain k hk3) (mul_nonneg hX20 (show (0 : ℝ) ≤ 1 + σ by linarith))
    refine h2.trans (le_trans (le_of_eq (by ring)) (h3.trans_eq (by ring)))
  have hsecond : ((twin n k).card : ℝ) * (regs n k).card / Xk n k ^ 2
      ≤ (1 + σ) ^ 2 * ((1 + σ) * Real.exp σ + σ) * Real.exp σ * Real.exp σ := by
    have hlim : Real.exp (-(1 / 2)) * Dk k ≤ Real.exp σ := by
      refine (limit_le hk3).trans (Real.exp_le_exp.2 ?_)
      have h1 : (1 : ℝ) / σ ≤ 2 * ((k : ℝ) - 2) := by
        have h2 : 1 / σ ≤ As n := by
          rw [hσdef, one_div_div]
          exact div_le_self ha0.le (by linarith)
        linarith
      have h3 := one_div_le_one_div_of_le (by positivity) h1
      rwa [one_div_one_div] at h3
    have htailsum : (1 + σ) * Real.exp (errT n k δ) + Real.exp ((k : ℝ) ^ 2 / 2 - (n : ℝ) ^ (1 / 10 : ℝ))
          ≤ (1 + σ) * Real.exp σ + σ :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 herr) (by linarith)) htail
    have hden : low ^ 2 ≤ Xk n k ^ 2 := pow_le_pow_left₀ hlow0.le hX 2
    have hD0 := Dk_pos hk3
    have key : X2 * (A ^ (2 * k) * (Dk k * Real.exp (-(((k : ℝ) - 1) ^ 2 / 2))))
        = low ^ 2 * ((Real.exp (-(1 / 2)) * Dk k) * Real.exp (2 * (k : ℝ) * ρ) *
          ((1 + σ) * Real.exp (errT n k δ) + Real.exp ((k : ℝ) ^ 2 / 2 - (n : ℝ) ^ (1 / 10 : ℝ)))) := by
      have eA : A ^ (2 * k) = (A ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      have ex : X2 * Real.exp (-(((k : ℝ) - 1) ^ 2 / 2))
          = Real.exp (-((k : ℝ) * (k - 1) / 2) - k * ρ) ^ 2 * (Real.exp (-(1 / 2)) * Real.exp (2 * (k : ℝ) * ρ) *
              ((1 + σ) * Real.exp (errT n k δ) + Real.exp ((k : ℝ) ^ 2 / 2 - (n : ℝ) ^ (1 / 10 : ℝ)))) := by
        rw [hX2, pow_two (Real.exp _)]
        simp only [add_mul, mul_add, one_mul, mul_assoc, ← Real.exp_add, mul_left_comm _ σ]
        ring_nf
      rw [eA, hlow]
      linear_combination ((A ^ k) ^ 2 * Dk k) * ex
    have h1 : X2 * (A ^ (2 * k) * (Dk k * Real.exp (-(((k : ℝ) - 1) ^ 2 / 2))))
        ≤ Xk n k ^ 2 * (Real.exp σ * Real.exp σ * ((1 + σ) * Real.exp σ + σ)) := by
      rw [key]
      refine mul_le_mul hden ?_ (by positivity) (sq_nonneg _)
      exact mul_le_mul (mul_le_mul hlim (Real.exp_le_exp.2 her) (Real.exp_pos _).le (Real.exp_pos _).le) htailsum
        (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine hnum.trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq ?_
    ring
  rw [emu_eq hkn]
  refine le_trans ?_ (final_le hσ.le hσ1)
  linarith

end

end Variance.Rate
