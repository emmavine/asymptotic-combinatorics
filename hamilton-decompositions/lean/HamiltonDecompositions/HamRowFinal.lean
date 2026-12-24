module

public import HamiltonDecompositions.HamRowTransfer

/-!
# `rowHam : RowHam`
-/

@[expose] public section

namespace HamiltonDecompositions.Row

open Finset Equiv MeasureTheory Complex Filter
open OneFactorizations.Common (mOn mem_mOn Om)
open TwoFactorizations (profiles degMats bsize Atypical)
open TwoFactorizations.Cell (cellsH halfs mem_halfs Fl mem_Fl)
open scoped Classical Real Topology

noncomputable section

/-! ## `β(n) √(n/π)` -/

theorem two_pow_mul_factorial_eq (n : ℕ) :
    (∏ i ∈ range n, ((2 * i + 2 : ℝ) / (2 * i + 1))) = 2 ^ n * n.factorial / (2 * n - 1).doubleFactorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (2 * (n + 1) - 1).doubleFactorial = (2 * n + 1) * (2 * n - 1).doubleFactorial := by
      cases n with
      | zero => rfl
      | succ m =>
        have e1 : 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 := by omega
        have e2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [e1, e2, Nat.doubleFactorial_add_two]
        congr 1
    have h0 : ((2 * n - 1).doubleFactorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    rw [prod_range_succ, ih, h, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem wallis_eq (n : ℕ) : Real.Wallis.W n * (2 * n + 1) = (∏ i ∈ range n, ((2 * i + 2 : ℝ) / (2 * i + 1))) ^ 2 := by
  induction n with
  | zero => simp [Real.Wallis.W]
  | succ n ih =>
    rw [Real.Wallis.W_succ, prod_range_succ, mul_pow, ← ih]
    push_cast
    field_simp
    ring

theorem beta_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ beta n * √(n / π) ∧ beta n * √(n / π) ≤ 1 + 1 / (4 * n) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hπ := Real.pi_pos
  set P := ∏ i ∈ range n, ((2 * i + 2 : ℝ) / (2 * i + 1)) with hP
  have hbeta : beta n = P / n := by
    have h : (n.factorial : ℝ) = n * (n - 1).factorial := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
    rw [hP, two_pow_mul_factorial_eq, h]
    unfold beta
    field_simp
  have hb0 : 0 ≤ beta n * √(n / π) := by
    unfold beta; positivity
  have hsq : (beta n * √(n / π)) ^ 2 = Real.Wallis.W n * (2 * n + 1) / (n * π) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hbeta, wallis_eq, ← hP]
    field_simp
  have h1 := Real.Wallis.le_W n
  have h2 := Real.Wallis.W_le n
  constructor
  · refine le_of_pow_le_pow_left₀ two_ne_zero hb0 ?_
    rw [one_pow, hsq, one_le_div (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * n + 1)
    refine le_trans ?_ h3
    have e : (2 * (n : ℝ) + 1) / (2 * n + 2) * (π / 2) * (2 * n + 1) = (2 * n + 1) ^ 2 * π / (4 * (n + 1)) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [hsq, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * n + 1)
    refine h3.trans ?_
    have e : (1 + 1 / (4 * (n : ℝ))) ^ 2 * (n * π) = π / 2 * (2 * n + 1) + π / (16 * n) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ π / (16 * (n : ℝ)) := by positivity
    linarith

theorem prod_near_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (h : ∀ i ∈ s, |f i - 1| ≤ θ)
    (hs : s.card * θ ≤ 1 / 2) : |∏ i ∈ s, f i - 1| ≤ 2 * (s.card * θ) := by
  have h0 : 0 ≤ (s.card : ℝ) * θ := by positivity
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hθ1 : θ ≤ 1 / 2 := by
    refine le_trans (le_mul_of_one_le_left hθ ?_) hs
    exact_mod_cast hne.card_pos
  have hf : ∀ i ∈ s, 1 - θ ≤ f i ∧ f i ≤ 1 + θ := fun i hi => by
    have := abs_le.1 (h i hi)
    constructor <;> linarith [this.1, this.2]
  have hlo : 1 - s.card * θ ≤ ∏ i ∈ s, f i := by
    have h1 := one_add_mul_le_pow (a := -θ) (by linarith) s.card
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
    refine h1.trans ?_
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by linarith) fun i hi => (hf i hi).1
  have hhi : ∏ i ∈ s, f i ≤ 1 + 2 * (s.card * θ) := by
    have h1 : ∏ i ∈ s, f i ≤ (1 + θ) ^ s.card := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun i hi => le_trans (by linarith) (hf i hi).1) fun i hi => (hf i hi).2
    have h2 : (1 + θ) ^ s.card ≤ Real.exp (s.card * θ) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp θ]) _
    have h3 : |(s.card : ℝ) * θ| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h3)).2
    have h5 : ((s.card : ℝ) * θ) ^ 2 ≤ s.card * θ := by nlinarith
    linarith
  rw [abs_le]; constructor <;> linarith

/-! ## The estimate of the factor -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem estimate {E : Type*} [Fintype E] [DecidableEq E] {d n : ℕ} {c : E → Fin 2 → Option (Fin d)}
    {kc : Fin (d + 1) → ℕ} {C t m : ℝ} (hC : 1 ≤ C) (ht0 : 0 < t) (ht : t ≤ 1 / (1000 * (C + 1)))
    (hN : ((2 * n + 1 : ℕ) : ℝ) * t ^ 200 = 1) (hlog : t ^ 2 * Real.log (2 * n + 1 : ℕ) ≤ 1)
    (hd : 2 ≤ d) (hk : ((d : ℝ) + 1) * t ≤ 2) (hE : Fintype.card E ≤ 2 * n + 1)
    (hm : m = 4 * (2 * n + 1 : ℕ) / (((d : ℝ) + 1) * (2 * ((d : ℝ) + 1) - 1)))
    (hc : ∀ v, c v 0 ≠ c v 1) (hpc : ∀ a b, a ≠ b → |(pc c a b : ℝ) - m| ≤ C * t ^ 20 * m)
    (hkc : ∀ j, |2 * (kc j : ℝ) - d * m| ≤ d * (C * t ^ 20 * m)) :
    |1 / 2 * (∏ j, beta (kc j)) * ((2 * π) ^ d)⁻¹ * (∫ θ in box (Fin d) π, Gf c θ).re - rowP (2 * n + 1) (d + 1)|
      ≤ (20 * C + 20) * ((d : ℝ) + 1) * t ^ 20 * rowP (2 * n + 1) (d + 1) := by
  set N := 2 * n + 1 with hNdef
  set NR : ℝ := (N : ℝ) with hNR
  set k : ℝ := (d : ℝ) + 1 with hkdef
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk0 : 0 < k := by positivity
  have hk3 : 3 ≤ k := by rw [hkdef]; linarith
  have hC0 : 0 ≤ C := by linarith
  have ht1 : t ≤ 1 := by
    refine ht.trans ?_
    rw [div_le_one (by positivity)]; linarith only [hC]
  have htC : (C + 1) * t ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ C + 1)
    refine this.trans_eq ?_
    field_simp
  have ht1000 : t ≤ 1 / 1000 := by
    refine le_trans ?_ htC
    exact le_mul_of_one_le_left ht0.le (by linarith)
  have hpow : ∀ a b : ℕ, a ≤ b → t ^ b ≤ t ^ a := fun a b h => pow_le_pow_of_le_one ht0.le ht1 h
  have hsmall : ∀ (K : ℝ) (a b : ℕ), K * t ≤ 1 → 0 ≤ K → a < b → K * t ^ b ≤ t ^ a := by
    intro K a b h1 h2 h3
    have h4 : t ^ b ≤ t ^ a * t := by rw [← pow_succ]; exact hpow _ _ h3
    calc K * t ^ b ≤ K * (t ^ a * t) := mul_le_mul_of_nonneg_left h4 h2
      _ = (K * t) * t ^ a := by ring
      _ ≤ 1 * t ^ a := mul_le_mul_of_nonneg_right h1 (pow_nonneg ht0.le _)
      _ = t ^ a := one_mul _
  have hNR0 : 0 < NR := by rw [hNR, hNdef]; positivity
  have hNR1 : 1 ≤ NR := by rw [hNR, hNdef]; exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
  have hNinv : NR⁻¹ = t ^ 200 := by
    rw [← one_div, div_eq_iff hNR0.ne', mul_comm]; exact hN.symm
  have hm0 : 0 < m := by
    rw [hm]; refine div_pos (by positivity) (mul_pos hk0 (by linarith))
  -- `m` is large
  have hminv : 1 ≤ m * (2 * t ^ 198) := by
    have h1 : m * (2 * t ^ 198) = 8 * NR * t ^ 198 / (k * (2 * k - 1)) := by rw [hm]; ring
    rw [h1, one_le_div (mul_pos hk0 (by linarith))]
    have h2 : k * (2 * k - 1) * t ^ 2 ≤ 8 := by
      have h3 : (k * t) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
      have h4 : k * (2 * k - 1) * t ^ 2 ≤ 2 * (k * t) ^ 2 := by
        nlinarith only [mul_nonneg hk0.le (sq_nonneg t)]
      linarith only [h3, h4]
    have h5 : NR * t ^ 198 * t ^ 2 = 1 := by rw [mul_assoc, ← pow_add]; exact hN
    refine le_of_mul_le_mul_right ?_ (pow_pos ht0 2)
    have : 8 * NR * t ^ 198 * t ^ 2 = 8 := by
      linear_combination 8 * h5
    rw [this]; exact h2
  have hmlow : ∀ X : ℝ, 0 ≤ X → X * (2 * t ^ 198) ≤ 1 → X ≤ m := by
    intro X hX h
    have h1 : X * (2 * t ^ 198) ≤ m * (2 * t ^ 198) := h.trans hminv
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hm1 : 1 ≤ m := hmlow 1 zero_le_one (by
    have := hsmall 2 0 198 (by linarith) zero_le_two (by norm_num)
    rw [pow_zero] at this; rwa [one_mul])
  -- the parameters
  set δ : ℝ := C * t ^ 20 with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hδt : δ ≤ t ^ 19 := hsmall C 19 20 (by linarith only [htC, ht0]) hC0 (by norm_num)
  have ht19 : t ^ 19 ≤ t := by simpa using hpow 1 19 (by norm_num)
  have hδ1 : δ ≤ 1 / 4 := by linarith
  have hL0 : 0 ≤ Real.log NR := Real.log_nonneg hNR1
  set ρ : ℝ := √(64 * k * Real.log NR / m) with hρdef
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρsq : ρ ^ 2 = 64 * k * Real.log NR / m := Real.sq_sqrt (by positivity)
  have hρ2 : ρ ^ 2 ≤ 256 * t ^ 195 := by
    rw [hρsq, div_le_iff₀ hm0]
    have h1 : k * Real.log NR * t ^ 3 ≤ 2 := by
      have e : k * Real.log NR * t ^ 3 = (k * t) * (t ^ 2 * Real.log NR) := by ring
      rw [e]
      have := mul_le_mul hk hlog (mul_nonneg (sq_nonneg t) hL0) zero_le_two
      linarith
    have h2 : 2 * t ^ 3 ≤ t ^ 3 * (4 * t ^ 195 * (m * (1 : ℝ))) * (1 : ℝ) ∨ True := Or.inr trivial
    have h3 : k * Real.log NR ≤ 4 * t ^ 195 * m := by
      refine le_of_mul_le_mul_right ?_ (pow_pos ht0 3)
      refine h1.trans ?_
      have e : 4 * t ^ 195 * m * t ^ 3 = 2 * (m * (2 * t ^ 198)) := by ring
      rw [e]; linarith
    linarith only [h3]
  have hρ97 : ρ ≤ 16 * t ^ 97 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    refine hρ2.trans ?_
    have := hpow 194 195 (by norm_num)
    have e : (16 * t ^ 97) ^ 2 = 256 * t ^ 194 := by ring
    rw [e]; linarith
  have h128 : 128 * t ^ 97 ≤ t ^ 20 := hsmall 128 20 97 (by linarith) (by norm_num) (by norm_num)
  have ht20 : t ^ 20 ≤ t := by simpa using hpow 1 20 (by norm_num)
  have hρ1 : ρ ≤ 1 / 8 := by linarith
  have hdk : (d : ℝ) ≤ k := by rw [hkdef]; linarith
  have hdt : (d : ℝ) * t ≤ 2 := (mul_le_mul_of_nonneg_right hdk ht0.le).trans hk
  have hdδ : (d : ℝ) * δ ≤ 1 / 4 := by
    have h1 : (d : ℝ) * δ ≤ d * t ^ 19 := mul_le_mul_of_nonneg_left hδt (Nat.cast_nonneg _)
    have h2 : (d : ℝ) * t ^ 19 = (d * t) * t ^ 18 := by ring
    have h3 : t ^ 18 ≤ t := by simpa using hpow 1 18 (by norm_num)
    have h4 := mul_le_mul hdt h3 (pow_nonneg ht0.le _) zero_le_two
    linarith
  set ε : ℝ := δ + 8 * ρ with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε : ε ≤ (C + 1) * t ^ 20 := by
    have : 8 * ρ ≤ t ^ 20 := by linarith
    rw [hεdef, hδdef]; linarith
  have hd2ε : (d : ℝ) ^ 2 * ε * t ^ 2 ≤ 4 * (C + 1) * t ^ 20 := by
    have e : (d : ℝ) ^ 2 * ε * t ^ 2 = (d * t) ^ 2 * ε := by ring
    rw [e]
    have h1 : ((d : ℝ) * t) ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (by positivity) hdt 2
      linarith
    have := mul_le_mul h1 hε hε0 (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hd2ε' : (d : ℝ) ^ 2 * ε ≤ 4 * (C + 1) * t ^ 18 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos ht0 2)
    refine hd2ε.trans_eq ?_
    ring
  have hs : (d : ℝ) ^ 2 * ε ≤ 1 := by
    have h1 : 4 * (C + 1) * t ^ 18 ≤ t ^ 0 := hsmall _ 0 18 (by linarith only [htC, ht0]) (by positivity) (by norm_num)
    rw [pow_zero] at h1
    exact hd2ε'.trans h1
  have hsq20 : ((d : ℝ) ^ 2 * ε) ^ 2 ≤ t ^ 20 := by
    have h1 := pow_le_pow_left₀ (by positivity) hd2ε' 2
    refine h1.trans ?_
    have e : (4 * (C + 1) * t ^ 18) ^ 2 = (4 * (C + 1) * t ^ 8) ^ 2 * t ^ 20 := by ring
    rw [e]
    refine mul_le_of_le_one_left (pow_nonneg ht0.le _) (pow_le_one₀ (by positivity) ?_)
    have := hsmall (4 * (C + 1)) 0 8 (by linarith only [htC, ht0]) (by positivity) (by norm_num)
    rwa [pow_zero] at this
  have hdm : (d : ℝ) ≤ m / 4 := by
    have h1 : 4 * (d : ℝ) ≤ m := by
      refine hmlow _ (by positivity) ?_
      have e : 4 * (d : ℝ) * (2 * t ^ 198) = 8 * (d * t) * t ^ 197 := by ring
      rw [e]
      have h2 := hsmall 16 0 197 (by linarith) (by norm_num) (by norm_num)
      rw [pow_zero] at h2
      refine le_trans ?_ h2
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht0.le _)
    linarith
  have hEN : (Fintype.card E : ℝ) ≤ NR := by rw [hNR]; exact_mod_cast hE
  have hρ4 : NR * ρ ^ 4 ≤ t ^ 20 := by
    have h1 : ρ ^ 4 ≤ (256 * t ^ 195) ^ 2 := by
      have e : ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      rw [e]; exact pow_le_pow_left₀ (sq_nonneg _) hρ2 2
    have h2 : NR * (256 * t ^ 195) ^ 2 = 65536 * t ^ 190 := by
      have e : NR * (256 * t ^ 195) ^ 2 = 65536 * (NR * t ^ 200) * t ^ 190 := by ring
      rw [e, hN, mul_one]
    refine (mul_le_mul_of_nonneg_left h1 hNR0.le).trans (h2.le.trans ?_)
    have h3 : (65536 : ℝ) * t ^ 190 = (65536 * t ^ 170) * t ^ 20 := by ring
    rw [h3]
    refine mul_le_of_le_one_left (pow_nonneg ht0.le _) ?_
    have h4 : t ^ 170 ≤ (1 / 1000) ^ 2 :=
      (hpow 2 170 (by norm_num)).trans (pow_le_pow_left₀ ht0.le ht1000 2)
    calc (65536 : ℝ) * t ^ 170 ≤ 65536 * (1 / 1000) ^ 2 := mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ ≤ 1 := by norm_num
  have hNE4 : (Fintype.card E : ℝ) * ρ ^ 4 ≤ t ^ 20 :=
    (mul_le_mul_of_nonneg_right hEN (by positivity)).trans hρ4
  have ht201 : t ^ 20 ≤ 1 := pow_le_one₀ ht0.le ht1
  -- the Gaussian tails
  have hexp : Real.exp (-(m * ρ ^ 2 / 16)) = NR⁻¹ ^ (4 * (d + 1)) := by
    have e : m * ρ ^ 2 / 16 = ((4 * (d + 1) : ℕ) : ℝ) * Real.log NR := by
      rw [hρsq, hkdef]; push_cast; field_simp; ring
    rw [e, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hNR0, inv_pow]
  have hdN : 2 * π * d ≤ NR := by
    have h1 : 2 * π * d * t ≤ 16 := by
      have := mul_le_mul (show 2 * π ≤ 8 by linarith [Real.pi_le_four]) hdt (by positivity) (by norm_num : (0:ℝ) ≤ 8)
      linarith only [this]
    refine le_of_mul_le_mul_right ?_ (pow_pos ht0 200)
    rw [hN]
    have e : 2 * π * d * t ^ 200 = (2 * π * d * t) * t ^ 199 := by ring
    rw [e]
    have h2 := hsmall 16 0 199 (by linarith) (by norm_num) (by norm_num)
    rw [pow_zero] at h2
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg ht0.le _)).trans h2
  have h2N : (2 : ℝ) ≤ NR := by
    refine le_trans ?_ hdN
    have := Real.pi_gt_three
    nlinarith only [this, hdR]
  have hinv1 : NR⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNR1
  have htail : ∀ X : ℝ, 0 ≤ X → ∀ e : ℕ, e + 1 ≤ 4 * (d + 1) → X ≤ NR ^ e →
      X * Real.exp (-(m * ρ ^ 2 / 16)) ≤ t ^ 20 := by
    intro X hX e he h
    rw [hexp]
    have h1 : NR⁻¹ ^ (4 * (d + 1)) ≤ NR⁻¹ ^ (e + 1) := pow_le_pow_of_le_one (by positivity) hinv1 he
    refine (mul_le_mul h h1 (by positivity) (by positivity)).trans ?_
    have h2 : NR ^ e * NR⁻¹ ^ (e + 1) = NR⁻¹ := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hNR0.ne', one_pow, one_mul]
    rw [h2, hNinv]
    exact hpow 20 200 (by norm_num)
  have htail1 : Real.exp (-(m * ρ ^ 2 / 16)) * √2 ^ d ≤ t ^ 20 := by
    rw [mul_comm]
    refine htail _ (by positivity) d (by omega) ?_
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans ?_ h2N) d
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have htail2 : ((Fintype.card E : ℝ) * d * (2 * π)) ^ d * Real.exp (-(m * ρ ^ 2 / 16)) ≤ t ^ 20 := by
    refine htail _ (by positivity) (2 * d) (by omega) ?_
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have e : (Fintype.card E : ℝ) * d * (2 * π) = Fintype.card E * (2 * π * d) := by ring
    rw [e, sq]
    exact mul_le_mul hEN hdN (by positivity) hNR0.le
  -- the integral
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hint := integral_Gf (W := Fin d) (c := c) (m := m) (δ := δ) (ρ := ρ) hc hpc hm1 hδ0 hδ1
    (by rwa [Fintype.card_fin]) hρ0 hρ1 (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    (hNE4.trans ht201)
  rw [Fintype.card_fin] at hint
  set D := Dn (Fin d) m with hD
  set Ig := G0 d (m / 8) with hIg
  have hDI : D * Ig = √(2 * π * m * k) ^ d / √k := by
    have := Dn_mul_G0 (W := Fin d) hm0
    rwa [Fintype.card_fin] at this
  have hDI0 : 0 < D * Ig := by
    rw [hDI]
    have h1 : 0 < √(2 * π * m * k) := Real.sqrt_pos.2 (by positivity)
    have h2 : 0 < √k := Real.sqrt_pos.2 hk0
    positivity
  set R := (∫ θ in box (Fin d) π, Gf c θ).re with hR
  set Z := R / (D * Ig) with hZ
  have hRZ : R = Z * (D * Ig) := by rw [hZ, div_mul_cancel₀ _ hDI0.ne']
  have hZ1 : |Z - 1| ≤ (4 * C + 2) * k * t ^ 20 := by
    have h1 : |R - D * Ig| ≤ (4 * (d * δ) + (Fintype.card E : ℝ) * ρ ^ 4
        + Real.exp (-(m * ρ ^ 2 / 16)) * √2 ^ d + 2 * ((d : ℝ) ^ 2 * ε) ^ 2
        + ((Fintype.card E : ℝ) * d * (2 * π)) ^ d * Real.exp (-(m * ρ ^ 2 / 16))) * (D * Ig) := by
      refine le_trans ?_ hint
      have e : R - D * Ig = ((∫ θ in box (Fin d) π, Gf c θ) - ((D * Ig : ℝ) : ℂ)).re := by
        rw [Complex.sub_re, Complex.ofReal_re]
      rw [e]; exact Complex.abs_re_le_norm _
    rw [hRZ] at h1
    have e : Z * (D * Ig) - D * Ig = (Z - 1) * (D * Ig) := by ring
    rw [e, abs_mul, abs_of_pos hDI0] at h1
    refine (le_of_mul_le_mul_right h1 hDI0).trans ?_
    have h2 : d * δ ≤ k * (C * t ^ 20) := mul_le_mul_of_nonneg_right hdk hδ0
    have h3 : 5 * t ^ 20 ≤ 2 * k * t ^ 20 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht0.le _)
    linarith
  -- the product of the factors of the colours
  set κ : ℝ := d * m / 2 with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]; have : (0 : ℝ) < d := by linarith
    positivity
  set θ : ℝ := (2 * C + 1) * t ^ 20 with hθ
  have hfac : ∀ j, |beta (kc j) * √(κ / π) - 1| ≤ θ := by
    intro j
    have h1 : |(kc j : ℝ) - κ| ≤ δ * κ := by
      have h2 := abs_le.1 (hkc j)
      rw [abs_le, hκ]
      constructor <;> linarith only [h2.1, h2.2]
    have h2 := abs_le.1 h1
    have hδκ : δ * κ ≤ κ / 4 := by
      have := mul_le_mul_of_nonneg_right hδ1 hκ0.le
      linarith only [this]
    have hkj : κ * (3 / 4) ≤ kc j := by linarith [h2.1]
    have hkj0 : (0 : ℝ) < kc j := lt_of_lt_of_le (by positivity) hkj
    have hkj1 : 1 ≤ kc j := Nat.one_le_iff_ne_zero.2 fun h => by rw [h] at hkj0; simp at hkj0
    have hκm : m ≤ κ := by
      rw [hκ]
      have := mul_le_mul_of_nonneg_right hdR hm0.le
      linarith
    have hbig : 1 ≤ (kc j : ℝ) * t ^ 20 := by
      have h3 : 4 * (t ^ 20)⁻¹ ≤ m := by
        refine hmlow _ (by positivity) ?_
        have e : 4 * (t ^ 20)⁻¹ * (2 * t ^ 198) = 8 * t ^ 178 := by
          have e2 : t ^ 198 = t ^ 20 * t ^ 178 := by rw [← pow_add]
          rw [e2]
          have : t ^ 20 ≠ 0 := pow_ne_zero _ ht0.ne'
          field_simp
          ring
        rw [e]
        have h4 := hsmall 8 0 178 (by linarith) (by norm_num) (by norm_num)
        rwa [pow_zero] at h4
      have h5 : (t ^ 20)⁻¹ ≤ (kc j : ℝ) := by
        have : 0 ≤ (t ^ 20)⁻¹ := by positivity
        linarith
      rw [inv_le_iff_one_le_mul₀ (pow_pos ht0 _)] at h5
      exact h5
    obtain ⟨b1, b2⟩ := beta_bounds hkj1
    set x := beta (kc j) * √((kc j : ℝ) / π) with hx
    set y := √(κ / kc j) with hy
    have hxy : beta (kc j) * √(κ / π) = x * y := by
      rw [hx, hy, mul_assoc, ← Real.sqrt_mul (by positivity)]
      have e : (kc j : ℝ) / π * (κ / kc j) = κ / π := by field_simp
      rw [e]
    have hy1 : 1 - δ ≤ y := by
      rw [hy, Real.le_sqrt (by linarith) (by positivity), le_div_iff₀ hkj0]
      have h3 : (kc j : ℝ) ≤ (1 + δ) * κ := by linarith [h2.2]
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 - δ))
      have h5 : (1 - δ) ^ 2 * (1 + δ) ≤ 1 := by
        nlinarith only [hδ0, hδ1, mul_nonneg hδ0 (mul_nonneg hδ0 (sub_nonneg.2 hδ1)), sq_nonneg δ]
      have h6 := mul_le_mul_of_nonneg_right h5 hκ0.le
      linarith
    have hy2 : y ≤ 1 + 2 * δ := by
      rw [hy, Real.sqrt_le_left (by linarith), div_le_iff₀ hkj0]
      have h3 : (1 - δ) * κ ≤ (kc j : ℝ) := by linarith [h2.1]
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 + 2 * δ))
      have h5 : 1 ≤ (1 + 2 * δ) ^ 2 * (1 - δ) := by
        nlinarith only [hδ0, hδ1, mul_nonneg hδ0 (mul_nonneg hδ0 (sub_nonneg.2 hδ1)), sq_nonneg δ]
      have h6 := mul_le_mul_of_nonneg_right h5 hκ0.le
      linarith
    have hη : 1 / (4 * (kc j : ℝ)) ≤ t ^ 20 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have e : t ^ 20 / 4 * (4 * (kc j : ℝ)) = (kc j : ℝ) * t ^ 20 := by ring
      rw [e]; exact hbig
    have hθ' : θ = 2 * δ + t ^ 20 := by rw [hθ, hδdef]; ring
    have ht20' : 0 ≤ t ^ 20 := pow_nonneg ht0.le _
    rw [hxy, abs_le]
    constructor
    · have h3 : y ≤ x * y := le_mul_of_one_le_left (Real.sqrt_nonneg _) b1
      linarith
    · have h3 : x ≤ 1 + t ^ 20 / 4 := by linarith
      have h4 := mul_le_mul h3 hy2 (Real.sqrt_nonneg _) (by positivity)
      have h5 : δ * t ^ 20 ≤ 1 / 4 * t ^ 20 := mul_le_mul_of_nonneg_right hδ1 ht20'
      linarith
  set Pr := ∏ j : Fin (d + 1), beta (kc j) * √(κ / π) with hPr
  have hθ0 : 0 ≤ θ := by positivity
  have hcard : ((univ : Finset (Fin (d + 1))).card : ℝ) = k := by rw [card_univ, Fintype.card_fin, hkdef]; push_cast; ring
  have hkθ : k * θ ≤ 1 / 2 := by
    have e : k * θ = (2 * C + 1) * (k * t) * t ^ 19 := by rw [hθ]; ring
    rw [e]
    have h1 := hsmall (4 * C + 2) 0 19 (by linarith only [htC, ht0]) (by positivity) (by norm_num)
    rw [pow_zero] at h1
    have h2 : (2 * C + 1) * (k * t) * t ^ 19 ≤ (4 * C + 2) * t ^ 19 := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0.le _)
      have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 2 * C + 1)
      linarith
    have h3 := hsmall (8 * C + 4) 0 19 (by linarith only [htC, ht0]) (by positivity) (by norm_num)
    rw [pow_zero] at h3
    linarith
  have hPr1 : |Pr - 1| ≤ (4 * C + 2) * k * t ^ 20 := by
    have := prod_near_one univ (fun j => beta (kc j) * √(κ / π)) hθ0 (fun j _ => hfac j) (by rwa [hcard])
    rw [hcard] at this
    refine this.trans_eq ?_
    rw [hθ]; ring
  have hZ2 : |Z| ≤ 2 := by
    have h1 : (4 * C + 2) * k * t ^ 20 ≤ 1 := by
      have e : (4 * C + 2) * k * t ^ 20 = (4 * C + 2) * (k * t) * t ^ 19 := by ring
      rw [e]
      have h2 := hsmall (8 * C + 4) 0 19 (by linarith only [htC, ht0]) (by positivity) (by norm_num)
      rw [pow_zero] at h2
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0.le _)) h2
      have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * C + 2)
      linarith
    have h3 := abs_add_le (Z - 1) 1
    rw [sub_add_cancel, abs_one] at h3
    linarith
  -- the main term
  set s := √(π / κ) with hs'
  have hbetaPr : ∏ j, beta (kc j) = Pr * s ^ (d + 1) := by
    have h1 : √(κ / π) * s = 1 := by
      rw [hs', ← Real.sqrt_mul (by positivity)]
      have : κ / π * (π / κ) = 1 := by
        have := Real.pi_ne_zero
        field_simp
      rw [this, Real.sqrt_one]
    rw [hPr, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc, ← mul_pow, h1, one_pow, mul_one]
  have hmain : 1 / 2 * s ^ (d + 1) * ((2 * π) ^ d)⁻¹ * (D * Ig) = rowP N (d + 1) := by
    set w := √(m * k / (2 * π)) with hw
    have h1 : √(2 * π * m * k) = 2 * π * w := by
      rw [hw, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have h2 : √(m * k / (2 * π)) * √(m * k / (2 * π)) = m * k / (2 * π) := Real.mul_self_sqrt (by positivity)
      have e : 2 * π * √(m * k / (2 * π)) * (2 * π * √(m * k / (2 * π)))
          = (2 * π) ^ 2 * (√(m * k / (2 * π)) * √(m * k / (2 * π))) := by ring
      rw [e, h2]
      have := Real.pi_ne_zero
      field_simp
    have hd0 : (0 : ℝ) < d := by linarith
    have h2 : s * w = √(k / d) := by
      rw [hs', hw, ← Real.sqrt_mul (by positivity)]
      congr 1
      rw [hκ]
      have := Real.pi_ne_zero
      field_simp
    have h2k : (0 : ℝ) < 2 * k - 1 := by linarith
    have h3 : s / √k = √π / √NR * √((2 * k - 1) / (2 * d)) := by
      rw [hs', ← Real.sqrt_div (by positivity), ← Real.sqrt_div Real.pi_pos.le, ← Real.sqrt_mul (by positivity)]
      congr 1
      rw [hκ, hm]
      have := Real.pi_ne_zero
      field_simp
      ring
    have h4 : rowP N (d + 1) = √π / (2 * √NR) * √((2 * k - 1) / (2 * d)) * √(k / d) ^ d := by
      unfold rowP
      have e1 : ((d + 1 : ℕ) : ℝ) = k := by rw [hkdef]; push_cast; ring
      have e2 : 2 * k - 2 = 2 * (d : ℝ) := by rw [hkdef]; ring
      have e3 : k - 1 = (d : ℝ) := by rw [hkdef]; ring
      rw [e1, e2, e3, ← hNR]
      congr 1
      rw [Real.sqrt_eq_rpow (k / d), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [h4, hDI, h1, ← h2]
    have e : √π / (2 * √NR) * √((2 * k - 1) / (2 * d)) = 1 / 2 * (s / √k) := by
      rw [h3]; ring
    rw [e, mul_pow, mul_pow]
    have : (2 * π) ^ d ≠ 0 := pow_ne_zero _ (by positivity)
    have : √k ≠ 0 := (Real.sqrt_pos.2 hk0).ne'
    field_simp
    ring
  have hrow0 : 0 ≤ rowP N (d + 1) := by
    have h0 : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) - 1) := by
      push_cast; rw [add_sub_cancel_right]; positivity
    unfold rowP
    exact mul_nonneg (by positivity) (Real.rpow_nonneg h0 _)
  have hfinal : 1 / 2 * (∏ j, beta (kc j)) * ((2 * π) ^ d)⁻¹ * R = rowP N (d + 1) * (Pr * Z) := by
    rw [hbetaPr, hRZ, ← hmain]; ring
  rw [hfinal]
  have e : rowP N (d + 1) * (Pr * Z) - rowP N (d + 1) = (Pr * Z - 1) * rowP N (d + 1) := by ring
  rw [e, abs_mul, abs_of_nonneg hrow0]
  refine mul_le_mul_of_nonneg_right ?_ hrow0
  have h1 : Pr * Z - 1 = (Pr - 1) * Z + (Z - 1) := by ring
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h2 := mul_le_mul hPr1 hZ2 (abs_nonneg _) (by positivity)
  have h3 : 0 ≤ k * t ^ 20 := mul_nonneg hk0.le (pow_nonneg ht0.le _)
  have h4 : 0 ≤ C * (k * t ^ 20) := mul_nonneg hC0 h3
  nlinarith

/-! ## The configuration model of a row -/

theorem row_model {N d : ℕ} (A : Fin N → Fin (d + 1) → Fin (d + 1) → Fin 3) (i : Fin (d + 1)) :
    ∃ t : ℝ, 0 ≤ t ∧ cellPr A (RowHC i) = t * (Xc fun v j => (A v i j).val) ∧
      cellPr A (RowAcyc A i) = t * (∏ j, Bc (fun v j => (A v i j).val) j univ : ℕ) := by
  set a : Fin N → Fin (d + 1) → ℕ := fun v j => (A v i j).val with ha
  have hS : ∀ j, Sc a j univ = cellsH A (toLex (i, j)) := by
    intro j
    unfold Sc cellsH
    rw [filter_true_of_mem fun _ _ => mem_univ _]
    rfl
  set Ω := Om (cellsH A) with hΩ
  set R := Rset a with hR
  have hRmem : ∀ r, r ∈ R ↔ ∀ j, r j ∈ mOn (cellsH A (toLex (i, j))) := by
    intro r
    rw [hR]; unfold Rset
    rw [Fintype.mem_piFinset]
    exact forall_congr' fun j => by rw [hS]
  have hΩmem : ∀ τ, τ ∈ Ω ↔ ∀ c, τ c ∈ mOn (cellsH A c) := fun τ => by
    rw [hΩ]; unfold OneFactorizations.Common.Om; rw [Fintype.mem_piFinset]
  set row : (Fin (d + 1) ×ₗ Fin (d + 1) → Perm (Fin N × Fin 2)) → Fin (d + 1) → Perm (Fin N × Fin 2) :=
    fun τ j => τ (toLex (i, j)) with hrow
  set repl : (Fin (d + 1) ×ₗ Fin (d + 1) → Perm (Fin N × Fin 2)) → (Fin (d + 1) → Perm (Fin N × Fin 2)) →
      Fin (d + 1) ×ₗ Fin (d + 1) → Perm (Fin N × Fin 2) :=
    fun τ r c => if (ofLex c).1 = i then r (ofLex c).2 else τ c with hrepl
  have hrr : ∀ τ r, row (repl τ r) = r := by
    intro τ r
    funext j
    simp only [hrow, hrepl, ofLex_toLex, if_true]
  have hback : ∀ τ r, repl (repl τ r) (row τ) = τ := by
    intro τ r
    funext c
    simp only [hrow, hrepl]
    split_ifs with h
    · congr 1
      rw [← h]
      rfl
    · rfl
  have hmemrow : ∀ τ ∈ Ω, row τ ∈ R := fun τ h => (hRmem _).2 fun j => (hΩmem _).1 h _
  have hmemrepl : ∀ τ ∈ Ω, ∀ r ∈ R, repl τ r ∈ Ω := by
    intro τ h r hr
    refine (hΩmem _).2 fun c => ?_
    simp only [hrepl]
    split_ifs with e
    · have h1 := (hRmem _).1 hr (ofLex c).2
      have e2 : toLex (i, (ofLex c).2) = c := by rw [← e]; rfl
      rwa [e2] at h1
    · exact (hΩmem _).1 h c
  have key : ∀ Q : (Fin (d + 1) → Perm (Fin N × Fin 2)) → Prop,
      (Fl Ω fun τ => Q (row τ)).card * R.card = (R.filter Q).card * Ω.card := by
    intro Q
    rw [← card_product, ← card_product]
    refine card_bij' (fun p _ => (row p.1, repl p.1 p.2)) (fun p _ => (repl p.2 p.1, row p.2))
      (fun p hp => ?_) (fun p hp => ?_) (fun p _ => ?_) (fun p _ => ?_)
    · obtain ⟨h1, h2⟩ := mem_product.1 hp
      obtain ⟨h1, h3⟩ := mem_Fl.1 h1
      exact mem_product.2 ⟨mem_filter.2 ⟨hmemrow _ h1, h3⟩, hmemrepl _ h1 _ h2⟩
    · obtain ⟨h1, h2⟩ := mem_product.1 hp
      obtain ⟨h1, h3⟩ := mem_filter.1 h1
      refine mem_product.2 ⟨mem_Fl.2 ⟨hmemrepl _ h2 _ h1, ?_⟩, hmemrow _ h2⟩
      rw [hrr]; exact h3
    · simp only [hback, hrr]
    · simp only [hrr, hback]
  have hRow : ∀ τ, RowHC i τ ↔ Gr (row τ) ∈ hams N := by
    intro τ
    unfold RowHC
    have : projG (univ.filter fun c => (ofLex c).1 = i) τ = Gr (row τ) := by
      unfold projG Gr
      congr 1
      funext u v
      refine propext ⟨?_, ?_⟩
      · rintro ⟨c, hc, ε, h⟩
        have h1 := (mem_filter.1 hc).2
        have e : toLex (i, (ofLex c).2) = c := by rw [← h1]; rfl
        exact ⟨(ofLex c).2, ε, by simp only [hrow]; rw [e]; exact h⟩
      · rintro ⟨j, ε, h⟩
        exact ⟨toLex (i, j), mem_filter.2 ⟨mem_univ _, rfl⟩, ε, h⟩
    rw [this]
  have hX : (R.filter fun r => Gr r ∈ hams N).card = Xc a := rfl
  have hY : (R.filter fun r => ∀ j, CellAcyc (cellsH A (toLex (i, j))) (r j)).card = ∏ j, Bc a j univ := by
    have e : (R.filter fun r => ∀ j, CellAcyc (cellsH A (toLex (i, j))) (r j))
        = Fintype.piFinset fun j => (mOn (Sc a j univ)).filter fun σ => ¬Cyc (Sc a j univ) σ := by
      ext r
      have h1 : ∀ j, r j ∈ mOn (cellsH A (toLex (i, j))) →
          (CellAcyc (cellsH A (toLex (i, j))) (r j) ↔ ¬Cyc (cellsH A (toLex (i, j))) (r j)) := by
        intro j h
        refine cellAcyc_iff h fun v hv => ?_
        unfold cellsH at hv ⊢
        rw [mem_halfs] at hv ⊢
        exact lt_trans (by decide : ((0 : Fin 2).val) < (1 : Fin 2).val) hv
      rw [mem_filter, hRmem, Fintype.mem_piFinset]
      simp only [mem_filter, hS]
      constructor
      · rintro ⟨h2, h3⟩ j
        exact ⟨h2 j, (h1 j (h2 j)).1 (h3 j)⟩
      · intro h
        exact ⟨fun j => (h j).1, fun j => (h1 j (h j).1).2 (h j).2⟩
    rw [e, Fintype.card_piFinset]
    rfl
  have hpr : ∀ (P : (Fin (d + 1) ×ₗ Fin (d + 1) → Perm (Fin N × Fin 2)) → Prop)
      (Q : (Fin (d + 1) → Perm (Fin N × Fin 2)) → Prop), (∀ τ, P τ ↔ Q (row τ)) →
      cellPr A P = (if Ω.card = 0 then 0 else (R.card : ℝ)⁻¹) * (R.filter Q).card := by
    intro P Q h
    have e : P = fun τ => Q (row τ) := funext fun τ => propext (h τ)
    unfold cellPr
    rw [← hΩ, e]
    split_ifs with h0
    · rw [h0, Nat.cast_zero, div_zero, zero_mul]
    · have hR0 : R.card ≠ 0 := by
        obtain ⟨τ, hτ⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
        exact (card_pos.2 ⟨_, hmemrow τ hτ⟩).ne'
      have h1 : ((Fl Ω fun τ => Q (row τ)).card : ℝ) * R.card = (R.filter Q).card * Ω.card := by
        exact_mod_cast key Q
      have h2 : (R.card : ℝ) ≠ 0 := by exact_mod_cast hR0
      have h3 : (Ω.card : ℝ) ≠ 0 := by exact_mod_cast h0
      rw [inv_mul_eq_div, div_eq_div_iff h3 h2]
      exact h1
  refine ⟨if Ω.card = 0 then 0 else (R.card : ℝ)⁻¹, ?_, ?_, ?_⟩
  · split_ifs
    · exact le_rfl
    · positivity
  · rw [hpr _ (fun r => Gr r ∈ hams N) hRow, ← hX]
    congr
  · rw [hpr (RowAcyc A i) (fun r => ∀ j, CellAcyc (cellsH A (toLex (i, j))) (r j)) fun τ => Iff.rfl, ← hY]
    congr

/-! ## The theorem -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **Proposition 5.2 (2), formula (5.3).** -/
theorem rowHam : RowHam := by
  intro C
  set C1 := max C 1 with hC1
  have hC11 : 1 ≤ C1 := le_max_right _ _
  refine ⟨20 * C1 + 20, ?_⟩
  have hNtop : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n + 1)) tendsto_id)
  have h1 : ∀ᶠ n : ℕ in atTop, 1000 * (C1 + 1) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp hNtop).eventually_ge_atTop _
  have h2 : ∀ᶠ n : ℕ in atTop, Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (1 / 100 : ℝ) := by
    have := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound one_pos
    filter_upwards [hNtop.eventually this, hNtop.eventually_ge_atTop 1] with n hn hn1
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg hn1), Real.norm_of_nonneg (by positivity)] at hn
    exact hn
  filter_upwards [h1, h2] with n hu hlog k hk3 hkb
  obtain ⟨N, hNdef⟩ : ∃ N, N = 2 * n + 1 := ⟨_, rfl⟩
  rw [← hNdef] at hu hlog ⊢
  intro A hA htyp i
  set NR : ℝ := (N : ℝ) with hNR
  have hNR0 : 0 < NR := by rw [hNR, hNdef]; positivity
  set u : ℝ := NR ^ (1 / 200 : ℝ) with hudef
  have hu0 : 0 < u := Real.rpow_pos_of_pos hNR0 _
  set t : ℝ := u⁻¹ with htdef
  have ht0 : 0 < t := inv_pos.2 hu0
  have ht : t ≤ 1 / (1000 * (C1 + 1)) := by
    rw [htdef, one_div]
    exact inv_anti₀ (by positivity) hu
  have hupow : ∀ e : ℕ, u ^ e = NR ^ ((e : ℝ) / 200) := by
    intro e
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hNR0.le]
    congr 1; ring
  have hu200 : u ^ 200 = NR := by
    rw [hupow]; norm_num
  have hN : NR * t ^ 200 = 1 := by
    rw [htdef, inv_pow, hu200, mul_inv_cancel₀ hNR0.ne']
  have hlog' : t ^ 2 * Real.log NR ≤ 1 := by
    have e : u ^ 2 = NR ^ (1 / 100 : ℝ) := by
      rw [hupow]; norm_num
    rw [htdef, inv_pow, inv_mul_le_iff₀ (pow_pos hu0 _), mul_one, e]
    exact hlog
  have hkt : (k : ℝ) * t ≤ 2 := by
    have hb : (bsize n : ℝ) ≤ u := by
      unfold bsize
      rw [hudef, hNR, hNdef]
      exact Nat.floor_le (by positivity)
    have h3 : (k : ℝ) ≤ 2 * u := by
      have : (k : ℝ) ≤ 2 * (bsize n : ℝ) := by exact_mod_cast hkb
      linarith
    rw [htdef, ← div_eq_mul_inv, div_le_iff₀ hu0]
    exact h3
  have h3N : 3 ≤ N := by
    have h3 : (3 : ℝ) ≤ u := le_trans (by linarith) hu
    have h4 : u ≤ u ^ 200 := le_self_pow₀ (by linarith) (by norm_num)
    rw [hu200] at h4
    have : (3 : ℝ) ≤ (N : ℝ) := h3.trans h4
    exact_mod_cast this
  have ht20 : NR ^ (-(1 / 10 : ℝ)) = t ^ 20 := by
    rw [htdef, inv_pow, hupow, ← Real.rpow_neg hNR0.le]
    norm_num
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hd : 2 ≤ d := by omega
  obtain ⟨q, hq0, hqX, hqY⟩ := row_model A i
  set a : Fin N → Fin (d + 1) → ℕ := fun v j => (A v i j).val with ha
  have hrow2 : ∀ v, ∑ j, a v j = 2 := by
    intro v
    have h1 := Fintype.mem_piFinset.1 hA v
    exact (mem_filter.1 h1).2.1 i
  have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  set m : ℝ := 4 * (N : ℝ) / (((d : ℝ) + 1) * (2 * ((d : ℝ) + 1) - 1)) with hm
  have hm0 : 0 < m := by
    have : (0 : ℝ) < 2 * ((d : ℝ) + 1) - 1 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      linarith
    exact div_pos (mul_pos (by norm_num) hNR0) (mul_pos (by positivity) this)
  have hpp : ∀ j j', j ≠ j' → |(pp a j j' : ℝ) - m| ≤ C1 * t ^ 20 * m := by
    intro j j' h
    have h1 : ¬(C * NR ^ (-(1 / 10 : ℝ)) * m < |(pp a j j' : ℝ) - m|) := by
      intro hlt
      refine htyp (Or.inr (Or.inr (Or.inl ⟨i, i, j, j', Or.inl ⟨rfl, h⟩, ?_⟩)))
      rw [← hNR, hcast]
      have e : (pp a j j' : ℝ) = ∑ v, (((A v i j).val * (A v i j').val : ℕ) : ℝ) := by
        unfold pp; rw [Nat.cast_sum]
      rw [e] at hlt
      convert hlt using 4
      all_goals push_cast; ring
    refine (not_lt.1 h1).trans ?_
    rw [ht20]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht0.le _)) hm0.le
  have hδ : C1 * t ^ 20 < 1 := by
    have h1 : t ^ 20 ≤ t := by
      have ht1 : t ≤ 1 := by
        refine ht.trans ?_
        rw [div_le_one (by positivity)]; linarith only [hC11]
      exact pow_le_of_le_one ht0.le ht1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans ht) (by positivity : (0 : ℝ) ≤ C1)
    refine lt_of_le_of_lt h2 ?_
    rw [mul_one_div, div_lt_one (by positivity)]; linarith only [hC11]
  have hpppos : ∀ j j', j ≠ j' → 0 < pp a j j' := by
    intro j j' h
    have h1 := (abs_le.1 (hpp j j' h)).1
    have h2 := mul_lt_mul_of_pos_right hδ hm0
    have : (0 : ℝ) < pp a j j' := by linarith
    exact_mod_cast this
  obtain ⟨E, _, _, c, kc, hE, hc, hpc, hcases⟩ := transfer a hrow2 h3N (by omega) hpppos
  have hrow0 : 0 ≤ rowP N (d + 1) := by
    have h0 : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) - 1) := by
      rw [hcast, add_sub_cancel_right]; positivity
    unfold rowP
    exact mul_nonneg (by positivity) (Real.rpow_nonneg h0 _)
  rw [hqX, hqY, ht20, hcast]
  set Y := ∏ j, Bc a j univ with hY
  rcases hcases with ⟨hX0, hY0⟩ | ⟨hkc, hX⟩
  · rw [hX0, hY0]
    simp
  have hpc' : ∀ x y, x ≠ y → |(pc c x y : ℝ) - m| ≤ C1 * t ^ 20 * m := by
    intro x y h
    set e := finSuccEquiv d with he
    have h' : e.symm x ≠ e.symm y := fun hh => h (e.symm.injective hh)
    have h1 := hpc _ _ h'
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    rw [h1]
    exact hpp _ _ h'
  have hkc' : ∀ j, |2 * (kc j : ℝ) - d * m| ≤ d * (C1 * t ^ 20 * m) := by
    intro j
    have hcard : (univ.erase j).card = d := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; rfl
    have h1 : 2 * (kc j : ℝ) - d * m = ∑ j' ∈ univ.erase j, ((pp a j j' : ℝ) - m) := by
      have h2 : 2 * (kc j : ℝ) = ∑ j' ∈ univ.erase j, (pp a j j' : ℝ) := by exact_mod_cast hkc j
      rw [h2, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul]
    rw [h1]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun j' hj' => hpp j j' (mem_erase.1 hj').1.symm).trans_eq ?_
    rw [sum_const, hcard, nsmul_eq_mul]
  have hest := estimate (c := c) (kc := kc) (n := n) (C := C1) (t := t) (m := m) hC11 ht0 ht
    (by rw [← hNdef]; exact hN) (by rw [← hNdef]; exact hlog') hd
    (by rwa [hcast] at hkt) (by rw [← hNdef]; exact hE) (by rw [← hNdef]) hc hpc' hkc'
  rw [← hNdef] at hest
  set PA := 1 / 2 * (∏ j, beta (kc j)) * ((2 * π) ^ d)⁻¹ * (∫ θ in box (Fin d) π, Gf c θ).re with hPA
  have e : q * (Xc a : ℝ) - rowP N (d + 1) * (q * (Y : ℝ)) = (PA - rowP N (d + 1)) * (q * (Y : ℝ)) := by
    rw [hX]; ring
  have hqY0 : 0 ≤ q * (Y : ℝ) := mul_nonneg hq0 (Nat.cast_nonneg _)
  rw [e, abs_mul, abs_of_nonneg hqY0]
  refine (mul_le_mul_of_nonneg_right hest hqY0).trans_eq ?_
  ring

end

end HamiltonDecompositions.Row
