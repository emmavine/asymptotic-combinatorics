module

public import LatinSeq.SmallBlock.Moments
public import LatinSeq.Counting.Scale

@[expose] public section

/-!
# Concentration for few rows: `StepSmallBlock`
-/

namespace LatinSeq.SmallBlock

open Finset Equiv Filter LatinSeq LatinSeq.Counting
open scoped Classical Topology

noncomputable section

variable {n k : ℕ}

/-! ## The main term -/

/-- The bound for the number of regular graphs of small degree. -/
def sparseMain (n k : ℕ) : ℝ :=
  ((n * k).factorial : ℝ) / (k.factorial : ℝ) ^ (2 * n) * Real.exp (-(((k : ℝ) - 1) ^ 2 / 2))

lemma sparseMain_pos (n k : ℕ) : 0 < sparseMain n k := by
  have h1 := factorial_pos' (n * k)
  have h2 := factorial_pos' k
  unfold sparseMain; positivity

/-- `D_k = (1 - 1/(k-1)²)^(-(k-1)²/2)`. -/
def Dk (k : ℕ) : ℝ := (1 - 1 / ((k : ℝ) - 1) ^ 2) ^ (-(((k : ℝ) - 1) ^ 2 / 2))

lemma base_pos (hk : 3 ≤ k) : 0 < 1 - 1 / ((k : ℝ) - 1) ^ 2 := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (4 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by nlinarith
  have : (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h2
  linarith

lemma Dk_pos (hk : 3 ≤ k) : 0 < Dk k := Real.rpow_pos_of_pos (base_pos hk) _

lemma gaussMain_pos (hn : 0 < n) (hk : 3 ≤ k) : 0 < gaussMain n k := by
  have h1 := factorial_pos' k
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h4 := Dk_pos hk
  unfold Dk at h4
  unfold gaussMain
  positivity

/-- `e^{-1/2} D_k ≤ exp (1/(2 (k-2)))`: the limit is `1`. -/
lemma limit_le (hk : 3 ≤ k) : Real.exp (-(1 / 2)) * Dk k ≤ Real.exp (1 / (2 * ((k : ℝ) - 2))) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hb := base_pos hk
  unfold Dk
  rw [Real.rpow_def_of_pos hb, ← Real.exp_add, Real.exp_le_exp]
  set m : ℝ := (k : ℝ) - 1 with hm
  have hm2 : 2 ≤ m := by rw [hm]; linarith
  have e2 : (k : ℝ) - 2 = m - 1 := by rw [hm]; ring
  rw [e2]
  have h := Real.one_sub_inv_le_log_of_pos hb
  have hm0 : (0 : ℝ) < m ^ 2 := by positivity
  have hm1 : (0 : ℝ) < m ^ 2 - 1 := by nlinarith
  have e : 1 - (1 - 1 / m ^ 2)⁻¹ = -(1 / (m ^ 2 - 1)) := by
    have : 1 - 1 / m ^ 2 = (m ^ 2 - 1) / m ^ 2 := by field_simp
    rw [this, inv_div]
    field_simp
    ring
  rw [e] at h
  have h3 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ m ^ 2 / 2 by positivity)
  have e3 : m ^ 2 / 2 * (-(1 / (m ^ 2 - 1))) = -(1 / 2) - 1 / (2 * (m ^ 2 - 1)) := by field_simp; ring
  have h4 : 1 / (2 * (m ^ 2 - 1)) ≤ 1 / (2 * (m - 1)) :=
    one_div_le_one_div_of_le (by linarith) (by nlinarith)
  linarith

/-- Stirling: `(nk)!` against its main term. -/
lemma factorial_upper {σ : ℝ} (hσ : 0 < σ) : ∀ᶠ n : ℕ in atTop, ∀ m ≥ n,
    (m.factorial : ℝ) ≤ (1 + σ) * (Real.sqrt (2 * Real.pi * m) * (m / Real.exp 1) ^ m) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h := Stirling.tendsto_stirlingSeq_sqrt_pi.eventually_le_const
    (show Real.sqrt Real.pi < (1 + σ) * Real.sqrt Real.pi by nlinarith)
  obtain ⟨n₀, h0⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn m hm
  have hm1 : 1 ≤ m := ((le_max_right _ _).trans hn).trans hm
  have hs := h0 m (((le_max_left _ _).trans hn).trans hm)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hp : 0 < Real.sqrt (2 * m) * (m / Real.exp 1) ^ m := by positivity
  unfold Stirling.stirlingSeq at hs
  rw [div_le_iff₀ hp] at hs
  refine hs.trans_eq ?_
  rw [show 2 * Real.pi * (m : ℝ) = Real.pi * (2 * m) by ring, Real.sqrt_mul Real.pi_pos.le]
  ring

/-- `gaussMain · sparseMain ≤ (1 + σ) (n!)^{2k} D_k e^{-(k-1)²/2}`. -/
lemma main_le {σ : ℝ} (hσ : 0 < σ) : ∀ᶠ n : ℕ in atTop, ∀ k, 3 ≤ k →
    gaussMain n k * sparseMain n k ≤
      (1 + σ) * (n.factorial : ℝ) ^ (2 * k) * (Dk k * Real.exp (-(((k : ℝ) - 1) ^ 2 / 2))) := by
  filter_upwards [factorial_upper hσ, eventually_gt_atTop 0] with n h hn k hk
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

/-! ## The moments -/

lemma emu_eq (hk : k ≤ n) : Emu n k (fun G => (ff n k G - 1) ^ 2)
    = ((twin n k).card : ℝ) * (regs n k).card / Xk n k ^ 2 - 2 * (((facts n k).card : ℝ) / Xk n k) + 1 := by
  have hM : ((regs n k).card : ℝ) ≠ 0 := (regs_card_pos hk).ne'
  have hP : Pz n k ≠ 0 := (Pz_pos hk).ne'
  have h1 : ∑ G ∈ regs n k, (Col k G : ℝ) = (facts n k).card := by exact_mod_cast sum_col (n := n) (k := k)
  have h2 : ∑ G ∈ regs n k, (Col k G : ℝ) ^ 2 = (twin n k).card := by exact_mod_cast sum_col_sq (n := n) (k := k)
  have h3 : ∑ G ∈ regs n k, (ff n k G - 1) ^ 2
      = ((twin n k).card : ℝ) / Pz n k ^ 2 - 2 * ((facts n k).card : ℝ) / Pz n k + (regs n k).card := by
    rw [← h1, ← h2, sum_div, mul_sum, sum_div, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun G _ => ?_
    unfold ff
    rw [Nat.cast_one]
    ring
  unfold Emu Xk
  rw [h3]
  field_simp

/-- The error of the typical cells. -/
def errT (n k : ℕ) (δ : ℝ) : ℝ :=
  (k : ℝ) ^ 2 * (2 * δ + 8 * k * (k ^ 2 + 1) / n + 4 * (k : ℝ) ^ 3 / n)

lemma twin_le {C δ : ℝ} (hk : 2 ≤ k) (hN : 16 * (k : ℝ) * (k ^ 2 + 1) ≤ n) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hC : C * (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ) :
    ((twin n k).card : ℝ) ≤ Real.exp (-((k : ℝ) ^ 2 / 2) + errT n k δ) * Ik n k +
      ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k),
        (if Atypical C π ∨ Atypical C ρ then gaussW π ρ else 0) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ((twin n k).card : ℝ) ≤ ∑ π : Fin n → Perm (Fin k), ∑ ρ : Fin n → Perm (Fin k), ((GoodM π ρ).card : ℝ) := by
    exact_mod_cast card_twin_le n k
  refine h1.trans ?_
  unfold Ik
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun π _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ρ _ => ?_
  have hW := gaussW_nonneg π ρ
  split_ifs with hat
  · have h2 : ((GoodM π ρ).card : ℝ) ≤ gaussW π ρ := by
      rw [← card_Tup_cells]
      exact_mod_cast card_le_univ _
    have h3 : 0 ≤ Real.exp (-((k : ℝ) ^ 2 / 2) + errT n k δ) * gaussW π ρ := by positivity
    linarith
  · rw [add_zero]
    rw [not_or] at hat
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have size : ∀ τ : Fin n → Perm (Fin k), ¬ Atypical C τ → ∀ i j, |((cell τ i j).card : ℝ) - n / k| ≤ δ * (n / k) := by
      intro τ hτ i j
      unfold Atypical at hτ
      rw [not_or] at hτ
      exact (le_of_not_gt fun h => hτ.1 ⟨i, j, h⟩).trans (mul_le_mul_of_nonneg_right hC (by positivity))
    have inter : ∀ τ : Fin n → Perm (Fin k), ¬ Atypical C τ → ∀ i i' j j', i ≠ i' → j ≠ j' →
        (n : ℝ) / (k * (k - 1)) * (1 - δ) ≤ ((cell τ i j ∩ cell τ i' j').card : ℝ) := by
      intro τ hτ i i' j j' hi hj
      unfold Atypical at hτ
      rw [not_or] at hτ
      have := le_of_not_gt fun h => hτ.2 ⟨i, i', j, j', hi, hj, h⟩
      have h4 := (abs_le.1 (this.trans (mul_le_mul_of_nonneg_right hC
        (div_nonneg hn0 (mul_nonneg (Nat.cast_nonneg _) hk1))))).1
      linarith
    exact good_le π ρ hk hN hδ0 hδ (size π hat.1) (inter π hat.1) (inter ρ hat.2)

/-! ## The step -/

set_option maxHeartbeats 2000000 in
-- one long assembly of explicit estimates
theorem stepSmallBlock : StepSmallBlock := by
  intro _ gauss tail sparse ε hε
  obtain ⟨C, hat⟩ := tail
  -- the final function of the common error `σ`
  set g : ℝ → ℝ := fun σ => (1 + σ) ^ 2 * ((1 + σ) * Real.exp σ + σ) * Real.exp σ * Real.exp σ
    - 2 * Real.exp (-σ) + 1 with hg
  have g0 : g 0 = 0 := by rw [hg]; norm_num
  have gc : Continuous g := by rw [hg]; fun_prop
  obtain ⟨σ, hσ, hgσ⟩ : ∃ σ > 0, g σ ≤ ε := by
    have h := (gc.tendsto 0).eventually_le_const (show g 0 < ε by rw [g0]; exact hε)
    obtain ⟨η, hη, h'⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨η / 2, by positivity, h' ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  obtain ⟨k1, hk1⟩ := exists_nat_ge (1 / σ)
  refine ⟨k1 + 3, ?_⟩
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hexp : ∀ᶠ n in atTop, Real.exp (-As n) ≤ σ :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_As).eventually_le_const hσ
  filter_upwards [gauss σ hσ, hat, sparse σ hσ, main_le hσ, tendsto_As.eventually_ge_atTop 4,
    ev_const_div (8 * C' + 1000) hσ, ev_er_le 2 (half_pos hσ), ev_const_div (2 * C') one_pos, hexp,
    ev_pow_le 1000 (p := 5) (by norm_num), eventually_gt_atTop 0]
    with n hIn hatn hmk hmain ha4 e1 e2 e4 e5 h1000 hn k hk0 hkb
  have hk3 : 3 ≤ k := by omega
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have ha1 : 1 ≤ As n := by linarith
  have ha0 : 0 < As n := by linarith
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
        have h2 : (k1 : ℝ) + 3 ≤ k := by exact_mod_cast hk0
        linarith [(Nat.cast_nonneg k1 : (0 : ℝ) ≤ k1)]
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
  refine le_trans ?_ hgσ
  simp only [hg]
  linarith

end

end LatinSeq.SmallBlock
