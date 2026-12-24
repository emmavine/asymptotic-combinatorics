module

public import TwoFactorizations.SmallDegrees
public import TwoFactorizations.SmallBlockTypical
public import TwoFactorizations.TwoFactorCount
public import OneFactorizations.SmallBlocks.SmallBlock

/-!
# The small block: `E (f_{2k} - 1)² → 0`
-/

@[expose] public section

namespace TwoFactorizations.SmallBlk

open Finset Filter Cell
open OneFactorizations (regs Emu)
open OneFactorizations.SmallBlocks (rS dfact_eq rS_bounds)
open scoped Classical Topology

noncomputable section

variable {n k : ℕ}

/-! ## The scale `a = N^(1/200)` -/

def As (n : ℕ) : ℝ := ((2 * n + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 200)

lemma As_nonneg (n : ℕ) : 0 ≤ As n := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma As_pow (n : ℕ) : As n ^ 200 = ((2 * n + 1 : ℕ) : ℝ) := by
  unfold As
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

lemma tendsto_As : Tendsto As atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
    (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id))

lemma bsize_le_As (n : ℕ) : (bsize n : ℝ) ≤ As n := Nat.floor_le (As_nonneg n)

lemma ev_const_div (c : ℝ) {σ : ℝ} (hσ : 0 < σ) : ∀ᶠ n in atTop, c / As n ≤ σ :=
  (tendsto_As.const_div_atTop c).eventually_le_const hσ

/-- A power of `a` over `N` is at most `1/a`. -/
lemma pow_div_le {n p : ℕ} {c : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ As n) (hp : p ≤ 199) :
    c * As n ^ p / ((2 * n + 1 : ℕ) : ℝ) ≤ c / As n := by
  have h0 : 0 < As n := by linarith
  rw [← As_pow n, div_le_div_iff₀ (by positivity) h0, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) hc

/-! ## The number of 2-factors, lower bound -/

/-- `√2 (N/e)^N e^(-3/4)`. -/
def Bm (N : ℕ) : ℝ := √2 * ((N : ℝ) / Real.exp 1) ^ N * Real.exp (-(3 / 4))

lemma Bm_pos {N : ℕ} (hN : 0 < N) : 0 < Bm N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold Bm; positivity

lemma stirling_lower {N : ℕ} (hN : 0 < N) :
    √2 * ((N : ℝ) / Real.exp 1) ^ N ≤ ((N - 1).factorial : ℝ) * √((N : ℝ) / Real.pi) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := Stirling.sqrt_pi_le_stirlingSeq hN.ne'
  unfold Stirling.stirlingSeq at h
  have hpi := Real.pi_pos
  rw [le_div_iff₀ (by positivity)] at h
  have hf : (N.factorial : ℝ) = N * (N - 1).factorial := by
    exact_mod_cast (Nat.mul_factorial_pred hN.ne').symm
  have h1 : √(2 * (N : ℝ)) = √2 * √N := Real.sqrt_mul (by norm_num) _
  have h2 : √((N : ℝ) / Real.pi) = √N / √Real.pi := Real.sqrt_div hN0.le _
  have h3 : √(N : ℝ) * √N = N := Real.mul_self_sqrt hN0.le
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 hpi
  rw [h1, hf] at h
  rw [h2, mul_div_assoc', le_div_iff₀ hp]
  refine le_of_mul_le_mul_right ?_ hs
  calc √2 * ((N : ℝ) / Real.exp 1) ^ N * √Real.pi * √N = √Real.pi * (√2 * √N * ((N : ℝ) / Real.exp 1) ^ N) := by ring
    _ ≤ N * (N - 1).factorial := h
    _ = ((N - 1).factorial : ℝ) * √N * √N := by rw [mul_assoc, h3]; ring

/-- `m₂ ≥ √2 (N/e)^N e^(-3/4) e^(-C/N)`. -/
lemma twoFactors_lower : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    Bm N * Real.exp (-(C / N)) ≤ (regs N 2).card := by
  obtain ⟨C, hC⟩ := twoFactorCount
  refine ⟨5 / 8 + |C|, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 3] with N h hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  rw [numTwoFactors_eq] at h
  have hfp : (0 : ℝ) < (N - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hpi := Real.pi_pos
  set M : ℝ := ((N - 1).factorial : ℝ) * √((N : ℝ) / Real.pi) * Real.exp (-(3 / 4)) with hM
  have hM0 : 0 < M := by positivity
  have hst : Bm N ≤ M := mul_le_mul_of_nonneg_right (stirling_lower (by omega)) (Real.exp_pos _).le
  have hc : 0 < ((regs N 2).card : ℝ) := by
    rw [← numTwoFactors_eq, TFC.numTwoFactors_eq_tc]
    have : ∀ m, 0 < TFC.tc (m + 3) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        match m with
        | 0 => decide
        | 1 => decide
        | 2 => decide
        | m + 3 =>
          rw [TFC.tc]
          have := ih (m + 2) (by omega)
          rw [show m + 2 + 3 = m + 3 + 2 by ring] at this
          positivity
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
    exact_mod_cast this m
  have h1 := (abs_le.1 h).1
  have h2 : C / (N : ℝ) ^ 2 ≤ |C| / N := by
    refine (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (abs_nonneg _) hN0 (le_self_pow₀ hN1 (by norm_num))
  have h3 : 5 / (8 * (N : ℝ)) = 5 / 8 / N := by field_simp
  have h4 : -((5 / 8 + |C|) / N) ≤ Real.log ((regs N 2).card / M) := by
    rw [add_div]; linarith
  have h5 := Real.exp_le_exp.2 h4
  rw [Real.exp_log (by positivity), le_div_iff₀ hM0, mul_comm] at h5
  exact (mul_le_mul_of_nonneg_right hst (Real.exp_pos _).le).trans h5

/-! ## The main term -/

/-- The factor `((2k-2)/(2k-1))^(-(k-1)²/2)`. -/
def Pf (k : ℕ) : ℝ := ((2 * (k : ℝ) - 2) / (2 * k - 1)) ^ (-(((k : ℝ) - 1) ^ 2 / 2))

lemma base_pos (hk : 3 ≤ k) : 0 < (2 * (k : ℝ) - 2) / (2 * k - 1) := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (by linarith) (by linarith)

/-- The two exponents cancel up to `1/(8m)`. -/
lemma limit_le (hk : 3 ≤ k) :
    Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2 + 2 * k * (k - 1)) ≤
      Real.exp (lam k + 1 / (8 * (2 * k - 1))) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold Pf
  rw [Real.rpow_def_of_pos (base_pos hk), ← Real.exp_add, Real.exp_le_exp]
  unfold lam
  set m : ℝ := 2 * (k : ℝ) - 1 with hm
  have hm5 : 5 ≤ m := by rw [hm]; linarith
  have hm0 : 0 < m := by linarith
  have ek : (k : ℝ) = (m + 1) / 2 := by rw [hm]; ring
  have eb : (2 * (k : ℝ) - 2) / m = 1 - 1 / m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hm0.ne', hm]; ring
  rw [eb, ek]
  clear_value m
  set x : ℝ := 1 / m with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one hm0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rwa [abs_of_nonneg hx0]) 2
  rw [abs_of_nonneg hx0, sum_range_succ, sum_range_one] at h
  have h1 := (abs_le.1 h).1
  norm_num at h1
  have h2 : -Real.log (1 - x) ≤ x + x ^ 2 / 2 + x ^ 3 / (1 - x) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ ((m + 1) / 2 - 1) ^ 2 / 2 by positivity)
  have hm1 : m - 1 ≠ 0 := by linarith
  have e3 : ((m + 1) / 2 - 1) ^ 2 / 2 * (x + x ^ 2 / 2 + x ^ 3 / (1 - x)) =
      (m - 1) ^ 2 / (8 * m) + (m - 1) ^ 2 / (16 * m ^ 2) + (m - 1) / (8 * m ^ 2) := by
    have : 1 - x = (m - 1) / m := by rw [hx]; field_simp
    rw [this, hx]; field_simp; ring
  have e4 : (m - 1) ^ 2 / (8 * m) + (m - 1) ^ 2 / (16 * m ^ 2) + (m - 1) / (8 * m ^ 2) +
      (-((4 * ((m + 1) / 2) ^ 2 - 1) / 4) + 3 * ((m + 1) / 2) / 2 + 2 * ((m + 1) / 2) * ((m + 1) / 2 - 1)) =
      ((m + 1) / 2) ^ 2 - ((m + 1) / 2) ^ 2 / (2 * m) + ((m + 1) / 2) ^ 2 / (4 * m ^ 2) + 1 / (8 * m) - 1 / (8 * m ^ 2) := by
    field_simp; ring
  have e5 : 0 ≤ 1 / (8 * m ^ 2) := by positivity
  rw [e3] at h3
  linarith

/-- The right-hand side of `GaussIntegral`. -/
def target (N k : ℕ) : ℝ :=
  (((2 * k).factorial : ℝ) / 2 ^ (2 * k)) ^ N * (2 * (N : ℝ) / (Real.exp 1 * k)) ^ (N * k) *
    (2 : ℝ) ^ ((k : ℝ) - 1 / 2) * Pf k

/-- The right-hand side of `SparseCount`. -/
def mkMain (N k : ℕ) : ℝ :=
  ((2 * N * k - 1).doubleFactorial : ℝ) / ((2 * k).factorial : ℝ) ^ N * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4))

lemma target_pos {N : ℕ} (hN : 0 < N) (hk : 3 ≤ k) : 0 < target N k := by
  have h1 : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h4 : 0 < Pf k := Real.rpow_pos_of_pos (base_pos hk) _
  unfold target
  positivity

lemma mkMain_pos (N k : ℕ) : 0 < mkMain N k := by
  have h1 : (0 : ℝ) < ((2 * N * k - 1).doubleFactorial : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos _
  have h2 : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold mkMain
  positivity

/-- All the powers cancel. -/
lemma main_le {N : ℕ} (hN : 0 < N) (hk : 3 ≤ k) :
    target N k * mkMain N k ≤
      Bm N ^ (2 * k) * (Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2)) := by
  have hk0 : 0 < k := by omega
  have hNk : 0 < N * k := Nat.mul_pos hN hk0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hP : 0 < Pf k := Real.rpow_pos_of_pos (base_pos hk) _
  have hf : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hd : ((2 * N * k - 1).doubleFactorial : ℝ) ≤ √2 * (2 * ((N * k : ℕ) : ℝ) / Real.exp 1) ^ (N * k) := by
    have e : 2 * N * k - 1 = 2 * (N * k) - 1 := by rw [mul_assoc]
    rw [e, dfact_eq hNk, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (rS_bounds hNk).2
  have h1 : mkMain N k ≤ √2 * (2 * ((N * k : ℕ) : ℝ) / Real.exp 1) ^ (N * k) / ((2 * k).factorial : ℝ) ^ N *
      Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4)) := by
    unfold mkMain
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (by positivity)) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h1 (target_pos hN hk).le).trans (le_of_eq ?_)
  have e2 : (2 : ℝ) ^ ((k : ℝ) - 1 / 2) = 2 ^ k / √2 := by
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have eB : Bm N ^ (2 * k) = 2 ^ k * (((N : ℝ) / Real.exp 1) ^ 2) ^ (N * k) * Real.exp (-(3 * k / 2)) := by
    unfold Bm
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    have a1 : √(2 : ℝ) ^ (2 * k) = 2 ^ k := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
    have a2 : (((N : ℝ) / Real.exp 1) ^ N) ^ (2 * k) = (((N : ℝ) / Real.exp 1) ^ 2) ^ (N * k) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [a1, a2]
    congr 2
    push_cast; ring
  have key : ((1 : ℝ) / 2 ^ (2 * k)) ^ N * (2 * (N : ℝ) / (Real.exp 1 * k)) ^ (N * k) *
      (2 * ((N * k : ℕ) : ℝ) / Real.exp 1) ^ (N * k) = (((N : ℝ) / Real.exp 1) ^ 2) ^ (N * k) := by
    have a3 : ((1 : ℝ) / 2 ^ (2 * k)) ^ N = (1 / 4) ^ (N * k) := by
      rw [one_div_pow, one_div_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 2; ring
    rw [a3, ← mul_pow, ← mul_pow]
    congr 1
    push_cast; field_simp; norm_num
  rw [eB, ← key]
  unfold target
  rw [e2]
  have hs : √(2 : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp (-(3 * (k : ℝ) / 2)) * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2) =
      Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hexp, div_pow ((2 * k).factorial : ℝ), div_pow (1 : ℝ), one_pow]
  generalize (2 * (N : ℝ) / (Real.exp 1 * k)) ^ (N * k) = Q
  generalize (2 * ((N * k : ℕ) : ℝ) / Real.exp 1) ^ (N * k) = R
  generalize ((2 : ℝ) ^ (2 * k)) ^ N = U
  have hF : ((2 * k).factorial : ℝ) ^ N ≠ 0 := by positivity
  generalize ((2 * k).factorial : ℝ) ^ N = F at hF ⊢
  field_simp

/-! ## The moments -/

/-- `N_{2k} P_{2k}`. -/
def Xk (n k : ℕ) : ℝ := ((regs (2 * n + 1) (2 * k)).card : ℝ) * Pz (2 * n + 1) k

lemma emu_eq (hk : k ≤ n) :
    Emu (2 * n + 1) (2 * k) (fun G => (ff (2 * n + 1) k G - 1) ^ 2)
      = ((twin (2 * n + 1) k).card : ℝ) * (regs (2 * n + 1) (2 * k)).card / Xk n k ^ 2
        - 2 * (((facts (2 * n + 1) k).card : ℝ) / Xk n k) + 1 := by
  have hM : ((regs (2 * n + 1) (2 * k)).card : ℝ) ≠ 0 := (card_regs_pos hk).ne'
  have hP : Pz (2 * n + 1) k ≠ 0 := (Pz_pos hk).ne'
  have h1 : ∑ G ∈ regs (2 * n + 1) (2 * k), (Col k G : ℝ) = (facts (2 * n + 1) k).card := by
    exact_mod_cast sum_col (N := 2 * n + 1) (k := k)
  have h2 : ∑ G ∈ regs (2 * n + 1) (2 * k), (Col k G : ℝ) ^ 2 = (twin (2 * n + 1) k).card := by
    exact_mod_cast sum_col_sq (N := 2 * n + 1) (k := k)
  have h3 : ∑ G ∈ regs (2 * n + 1) (2 * k), (ff (2 * n + 1) k G - 1) ^ 2
      = ((twin (2 * n + 1) k).card : ℝ) / Pz (2 * n + 1) k ^ 2
        - 2 * ((facts (2 * n + 1) k).card : ℝ) / Pz (2 * n + 1) k + (regs (2 * n + 1) (2 * k)).card := by
    rw [← h1, ← h2, sum_div, mul_sum, sum_div, card_eq_sum_ones, Nat.cast_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun G _ => ?_
    unfold ff
    rw [Nat.cast_one]
    ring
  unfold Emu Xk
  rw [h3]
  field_simp

/-- The second moment, from the typical and the atypical profiles. -/
lemma twin_le {N : ℕ} {C δ : ℝ} (hk : 3 ≤ k) (hN : 1000 * (k : ℝ) ^ 6 ≤ N) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hC : C * (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ)
    (hat : ∑ A ∈ (profiles N k).filter (Atypical C), gaussW A ≤ Real.exp (-((N : ℝ) ^ (1 / 10 : ℝ))) * Ik N k) :
    ((twin N k).card : ℝ) ≤ (Real.exp (-lam k + errT N k δ) + Real.exp (-((N : ℝ) ^ (1 / 10 : ℝ)))) * Ik N k := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hm : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have h1 := card_twin_le N k
  rw [← sum_filter_add_sum_filter_not (profiles N k) (Atypical C)] at h1
  have a1 := (sum_le_sum (s := (profiles N k).filter (Atypical C)) fun A _ => goodM_le_gaussW A).trans hat
  have a2 : ∑ A ∈ (profiles N k).filter (fun A => ¬Atypical C A), ((facA A : ℕ) : ℝ)⁻¹ * (GoodM A).card ≤
      Real.exp (-lam k + errT N k δ) * Ik N k := by
    have a3 : ∀ A ∈ (profiles N k).filter (fun A => ¬Atypical C A), ((facA A : ℕ) : ℝ)⁻¹ * (GoodM A).card ≤
        Real.exp (-lam k + errT N k δ) * gaussW A := by
      intro A hA
      have hA' := (mem_filter.1 hA).2
      unfold Atypical at hA'
      simp only [not_or] at hA'
      obtain ⟨t1, t2, t3, t4⟩ := hA'
      have g := good_typical A hk hN hδ0 hδ (fun i j => ?_) (fun i j => ?_) (fun i i' j j' h => ?_)
        (fun i i' j j' hi hj => ?_)
      · rw [gaussW_eq]
        have := mul_le_mul_of_nonneg_left g (show (0 : ℝ) ≤ ((facA A : ℕ) : ℝ)⁻¹ by positivity)
        linarith
      · have := le_of_not_gt fun h => t1 ⟨i, j, h⟩
        exact this.trans (mul_le_mul_of_nonneg_right hC (by positivity))
      · have := le_of_not_gt fun h => t2 ⟨i, j, h⟩
        exact this.trans (mul_le_mul_of_nonneg_right hC (by positivity))
      · have := le_of_not_gt fun h' => t3 ⟨i, i', j, j', h, h'⟩
        have h4 := (abs_le.1 (this.trans (mul_le_mul_of_nonneg_right hC (by positivity)))).1
        linarith
      · have := le_of_not_gt fun h' => t4 ⟨i, i', j, j', hi, hj, h'⟩
        have h4 := (abs_le.1 (this.trans (mul_le_mul_of_nonneg_right hC (by positivity)))).1
        linarith
    refine (sum_le_sum a3).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => gaussW_nonneg A
  rw [add_mul]
  linarith

lemma lam_le (hk : 3 ≤ k) : lam k ≤ (k : ℝ) ^ 2 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold lam
  have hm : (5 : ℝ) ≤ 2 * k - 1 := by linarith
  have : (k : ℝ) ^ 2 / (4 * (2 * (k : ℝ) - 1) ^ 2) ≤ (k : ℝ) ^ 2 / (2 * (2 * k - 1)) := by
    refine div_le_div_of_nonneg_left (by positivity) (by linarith) ?_
    nlinarith
  linarith

lemma small_sq {x σ : ℝ} (hx : 3 ≤ x) (hσ : 0 < σ) (h : 40 ≤ σ * x) : 20 / (2 * x - 1) ^ 2 ≤ σ / 2 := by
  have h1 : x ≤ (2 * x - 1) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by nlinarith)]
  have := mul_le_mul_of_nonneg_left h1 hσ.le
  linarith

lemma small_lin {x σ : ℝ} (hx : 3 ≤ x) (hσ : 0 < σ) (h : 40 ≤ σ * x) : 1 / (8 * (2 * x - 1)) ≤ σ := by
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hx hσ.le
  linarith [mul_nonneg hσ.le (show (0 : ℝ) ≤ x - 1 by linarith)]

/-- The assembly: the second moment is at most `(1+σ)² (e^σ + σ) e^(3σ)` times the square of the mean. -/
lemma ratio_le {σ δ C2 I M W : ℝ} (hk : 3 ≤ k) (hn : 0 < n) (hσ : 0 < σ)
    (hK : 100 * (2 * k + 1) ≤ 2 * n + 1)
    (herr : errT (2 * n + 1) k δ ≤ σ) (her : 2 * k * SmallDeg.er (2 * n + 1) k ≤ σ)
    (hlim : 1 / (8 * (2 * (k : ℝ) - 1)) ≤ σ) (htail : Real.exp (lam k - ((2 * n + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ)) ≤ σ)
    (hC2 : 2 * k * (C2 / ((2 * n + 1 : ℕ) : ℝ)) ≤ σ)
    (hB : Bm (2 * n + 1) * Real.exp (-(C2 / ((2 * n + 1 : ℕ) : ℝ))) ≤ (regs (2 * n + 1) 2).card)
    (hI0 : 0 ≤ I) (hI : I ≤ (1 + σ) * target (2 * n + 1) k) (hM0 : 0 ≤ M) (hM : M ≤ (1 + σ) * mkMain (2 * n + 1) k)
    (hW : W ≤ (Real.exp (-lam k + errT (2 * n + 1) k δ) +
      Real.exp (-(((2 * n + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ)))) * I) :
    W * M / Xk n k ^ 2 ≤ (1 + σ) ^ 2 * (Real.exp σ + σ) * Real.exp σ * Real.exp σ * Real.exp σ := by
  set N := 2 * n + 1 with hN
  have hNpos : 0 < N := by omega
  set A : ℝ := ((regs N 2).card : ℝ) with hA
  have hA0 : 0 < A := lt_of_lt_of_le (mul_pos (Bm_pos hNpos) (Real.exp_pos _)) hB
  set e := SmallDeg.er N k with he
  set low : ℝ := A ^ k * Real.exp (-((k : ℝ) * (k - 1)) - k * e) with hlow
  have hlow0 : 0 < low := by positivity
  have hX : low ≤ Xk n k := (SmallDeg.mean_bounds hK (le_refl k)).1
  have hX0 : 0 < Xk n k := lt_of_lt_of_le hlow0 hX
  set X2 : ℝ := Real.exp (-lam k + errT N k δ) + Real.exp (-((N : ℝ) ^ (1 / 10 : ℝ))) with hX2
  have hX20 : 0 ≤ X2 := by positivity
  have ht := target_pos hNpos hk
  have hmk := mkMain_pos N k
  have hnum : W * M ≤ (1 + σ) ^ 2 * (X2 * (target N k * mkMain N k)) := by
    have h1 := hW.trans (mul_le_mul_of_nonneg_left hI hX20)
    have h2 := mul_le_mul h1 hM hM0 (mul_nonneg hX20 (mul_nonneg (by linarith) ht.le))
    exact h2.trans_eq (by ring)
  have hP : 0 < Pf k := Real.rpow_pos_of_pos (base_pos hk) _
  have hBpos := Bm_pos hNpos
  -- `Bm^(2k) ≤ low² e^(...)`
  have hBlow : Bm N ^ (2 * k) * Real.exp (-(2 * (k : ℝ) * (k - 1))) ≤ low ^ 2 * (Real.exp σ * Real.exp σ) := by
    have h1 : Bm N ≤ A * Real.exp (C2 / N) := by
      have := mul_le_mul_of_nonneg_right hB (Real.exp_pos (C2 / (N : ℝ))).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
    have h2 := pow_le_pow_left₀ hBpos.le h1 (2 * k)
    rw [mul_pow, ← Real.exp_nat_mul] at h2
    have h3 : Real.exp (((2 * k : ℕ) : ℝ) * (C2 / N)) ≤ Real.exp σ := Real.exp_le_exp.2 (by push_cast; exact hC2)
    have h4 : Real.exp (2 * k * e) ≤ Real.exp σ := Real.exp_le_exp.2 her
    have e1 : low ^ 2 * Real.exp (2 * k * e) = A ^ (2 * k) * Real.exp (-(2 * (k : ℝ) * (k - 1))) := by
      rw [hlow, mul_pow, ← pow_mul, mul_comm k 2, sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2; ring
    calc Bm N ^ (2 * k) * Real.exp (-(2 * (k : ℝ) * (k - 1)))
        ≤ A ^ (2 * k) * Real.exp σ * Real.exp (-(2 * (k : ℝ) * (k - 1))) :=
          mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (Real.exp_pos _).le
      _ = low ^ 2 * Real.exp (2 * k * e) * Real.exp σ := by rw [e1]; ring
      _ ≤ low ^ 2 * Real.exp σ * Real.exp σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (Real.exp_pos _).le
      _ = _ := by ring
  have h5 : X2 * (target N k * mkMain N k) ≤
      low ^ 2 * (Real.exp σ * Real.exp σ) * (Real.exp σ * (Real.exp σ + σ)) := by
    have a1 := mul_le_mul_of_nonneg_left (main_le hNpos hk) hX20
    have a2 : Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2) ≤
        Real.exp (-(2 * (k : ℝ) * (k - 1))) * (Real.exp (lam k) * Real.exp σ) := by
      have l := limit_le hk
      have e2 : Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2 + 2 * k * (k - 1)) =
          Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2) * Real.exp (2 * k * (k - 1)) := by
        rw [Real.exp_add _ (2 * (k : ℝ) * (k - 1))]; ring
      rw [e2] at l
      have l2 : Real.exp (lam k + 1 / (8 * (2 * (k : ℝ) - 1))) ≤ Real.exp (lam k) * Real.exp σ := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have l3 := mul_le_mul_of_nonneg_left (l.trans l2) (Real.exp_pos (-(2 * (k : ℝ) * (k - 1)))).le
      refine le_trans (le_of_eq ?_) l3
      have e3 : Real.exp (-(2 * (k : ℝ) * (k - 1))) * Real.exp (2 * k * (k - 1)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination -(Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2)) * e3
    have a3 : X2 * Real.exp (lam k) ≤ Real.exp σ + σ := by
      rw [hX2, add_mul, ← Real.exp_add, ← Real.exp_add]
      refine add_le_add (Real.exp_le_exp.2 (by linarith)) (le_trans (Real.exp_le_exp.2 ?_) htail)
      linarith
    refine a1.trans ?_
    calc X2 * (Bm N ^ (2 * k) * (Pf k * Real.exp (-((4 * (k : ℝ) ^ 2 - 1) / 4) + 3 * k / 2)))
        ≤ X2 * (Bm N ^ (2 * k) * (Real.exp (-(2 * (k : ℝ) * (k - 1))) * (Real.exp (lam k) * Real.exp σ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a2 (by positivity)) hX20
      _ = (Bm N ^ (2 * k) * Real.exp (-(2 * (k : ℝ) * (k - 1)))) * (Real.exp σ * (X2 * Real.exp (lam k))) := by ring
      _ ≤ low ^ 2 * (Real.exp σ * Real.exp σ) * (Real.exp σ * (Real.exp σ + σ)) :=
          mul_le_mul hBlow (mul_le_mul_of_nonneg_left a3 (Real.exp_pos _).le) (by positivity) (by positivity)
  have hden : low ^ 2 ≤ Xk n k ^ 2 := pow_le_pow_left₀ hlow0.le hX 2
  rw [div_le_iff₀ (by positivity)]
  refine hnum.trans ?_
  have h6 : 0 ≤ (Real.exp σ * Real.exp σ) * (Real.exp σ * (Real.exp σ + σ)) := by positivity
  have h7 := h5.trans (le_trans (le_of_eq (mul_assoc _ _ _)) (mul_le_mul_of_nonneg_right hden h6))
  refine (mul_le_mul_of_nonneg_left h7 (sq_nonneg _)).trans_eq ?_
  ring

end

end TwoFactorizations.SmallBlk

namespace TwoFactorizations

open Finset Filter Cell SmallBlk
open scoped Topology

/-- **The small block**, from the Gaussian estimate (and from the small degrees, the sparse count and the number of 2-factors, which are
proved). -/
theorem stepSmallBlock : StepSmallBlock := by
  intro _ sparse gauss ε hε
  obtain ⟨hI, C, hat⟩ := gauss
  obtain ⟨C2, hC20, hC2⟩ := twoFactors_lower
  -- the final function of the common error `σ`
  set g : ℝ → ℝ := fun σ => (1 + σ) ^ 2 * (Real.exp σ + σ) * Real.exp σ * Real.exp σ * Real.exp σ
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
  refine ⟨k1 + 3, ?_⟩
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hexp : ∀ᶠ n in atTop, Real.exp (-As n) ≤ σ :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_As).eventually_le_const hσ
  have two : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp; omega) tendsto_id
  filter_upwards [hI σ hσ, hat, sparse σ hσ, two.eventually hC2, tendsto_As.eventually_ge_atTop 4,
    ev_const_div (80 * C') hσ, ev_const_div (4 * C') one_pos, ev_const_div 20480 hσ, ev_const_div (4 * C2) hσ,
    hexp, eventually_gt_atTop 0]
    with n hIn hatn hmk hB ha4 e1 e2 e3 e4 e5 hn k hk0 hkb
  have hk3 : 3 ≤ k := by omega
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have ha1 : 1 ≤ As n := by linarith
  have ha0 : 0 < As n := by linarith
  have hka : (k : ℝ) ≤ 2 * As n := by
    have h : (k : ℝ) ≤ 2 * (bsize n : ℝ) := by exact_mod_cast hkb
    linarith [bsize_le_As n]
  have hN0 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hk2a : (k : ℝ) ^ 2 ≤ 4 * As n ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hka 2
    linarith [show (2 * As n) ^ 2 = 4 * As n ^ 2 by ring]
  have hk6a : (k : ℝ) ^ 6 ≤ 64 * As n ^ 6 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hka 6
    linarith [show (2 * As n) ^ 6 = 64 * As n ^ 6 by ring]
  have h1000 : 1000 * (k : ℝ) ^ 6 ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    have h2 : (64000 : ℝ) * As n ^ 6 ≤ As n ^ 10 * As n ^ 6 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := pow_le_pow_left₀ (by norm_num) ha4 10
      linarith [show (4 : ℝ) ^ 10 = 1048576 by norm_num]
    rw [← pow_add] at h2
    rw [← As_pow n]
    have h3 : As n ^ (10 + 6) ≤ As n ^ 200 := pow_le_pow_right₀ ha1 (by norm_num)
    linarith
  have hkN : 1000 * k ≤ 2 * n + 1 := by
    have h1 : (k : ℝ) ≤ (k : ℝ) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : 1000 * (k : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast h2
  have hK : 100 * (2 * k + 1) ≤ 2 * n + 1 := by omega
  have hkn : k ≤ n := by omega
  -- the error `δ`
  set δ := C' * (As n ^ 20)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hinv : (As n ^ 20)⁻¹ ≤ (As n)⁻¹ := inv_anti₀ ha0 (le_self_pow₀ ha1 (by norm_num))
  have hδ2 : δ ≤ 1 / 4 := by
    have h1 : δ ≤ C' / As n := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv hC'0
    have h2 : 4 * C' / As n = 4 * (C' / As n) := by ring
    linarith
  have h20 : As n ^ 20 = ((2 * n + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ) := by
    unfold As
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hCd : C * ((2 * n + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← h20, hδ]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- the large `k`
  have hkσ : 40 / σ ≤ k := by
    have h2 : (k1 : ℝ) + 3 ≤ k := by exact_mod_cast hk0
    linarith
  have h40 : 40 ≤ σ * k := by rwa [div_le_iff₀ hσ, mul_comm] at hkσ
  have hlim : 1 / (8 * (2 * (k : ℝ) - 1)) ≤ σ := small_lin hk' hσ h40
  have herr : errT (2 * n + 1) k δ ≤ σ := by
    have a1 : 5 * (k : ℝ) ^ 2 * δ ≤ σ / 4 := by
      have h1 : (k : ℝ) ^ 2 * δ ≤ 4 * As n ^ 2 * (C' * (As n ^ 3)⁻¹) := by
        refine mul_le_mul hk2a ?_ hδ0 (by positivity)
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (pow_le_pow_right₀ ha1 (by norm_num))) hC'0
      have h2 : 4 * As n ^ 2 * (C' * (As n ^ 3)⁻¹) = 4 * C' / As n := by field_simp
      have h3 : 80 * C' / As n = 20 * (4 * C' / As n) := by ring
      linarith
    have a2 : 80 * (k : ℝ) ^ 6 / ((2 * n + 1 : ℕ) : ℝ) ≤ σ / 4 := by
      have h1 := pow_div_le (n := n) (p := 6) (c := 5120) (by norm_num) ha1 (by norm_num)
      have h2 : 80 * (k : ℝ) ^ 6 / ((2 * n + 1 : ℕ) : ℝ) ≤ 5120 * As n ^ 6 / ((2 * n + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hN0.le
      have h3 : (20480 : ℝ) / As n = 4 * (5120 / As n) := by ring
      linarith
    have a3 : 20 / (2 * (k : ℝ) - 1) ^ 2 ≤ σ / 2 := small_sq hk' hσ h40
    unfold errT
    linarith
  have her : 2 * (k : ℝ) * SmallDeg.er (2 * n + 1) k ≤ σ := by
    unfold SmallDeg.er
    rw [mul_div_assoc']
    have h1 : 2 * (k : ℝ) * (61 * (2 * k + 1) ^ 2) ≤ 6100 * As n ^ 3 := by
      have h2 : (2 * (k : ℝ) + 1) ^ 2 ≤ (5 * As n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 := mul_le_mul (show 2 * (k : ℝ) ≤ 4 * As n by linarith)
        (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 61 by norm_num)) (by positivity) (by positivity)
      exact h3.trans_eq (by ring)
    refine (div_le_div_of_nonneg_right h1 hN0.le).trans ?_
    refine (pow_div_le (n := n) (p := 3) (c := 6100) (by norm_num) ha1 (by norm_num)).trans (le_trans ?_ e3)
    exact div_le_div_of_nonneg_right (by norm_num) ha0.le
  have hC2k : 2 * (k : ℝ) * (C2 / ((2 * n + 1 : ℕ) : ℝ)) ≤ σ := by
    refine le_trans ?_ e4
    refine le_trans ?_ (pow_div_le (n := n) (p := 1) (c := 4 * C2) (by positivity) ha1 (by norm_num))
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hN0.le
    have := mul_le_mul_of_nonneg_right hka hC20.le
    rw [pow_one]; linarith
  have htail : Real.exp (lam k - ((2 * n + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ)) ≤ σ := by
    refine le_trans (Real.exp_le_exp.2 ?_) e5
    rw [← h20]
    have h1 : 5 * As n ^ 2 ≤ As n ^ 20 := by
      have h5 : (5 : ℝ) ≤ As n ^ 18 := by
        have h7 : As n ^ 2 ≤ As n ^ 18 := pow_le_pow_right₀ ha1 (by norm_num)
        have h8 := pow_le_pow_left₀ (by norm_num) ha4 2
        linarith [show (4 : ℝ) ^ 2 = 16 by norm_num]
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (As n))
      rwa [← pow_add] at h6
    have h2 : As n ≤ As n ^ 2 := le_self_pow₀ ha1 (by norm_num)
    have := lam_le hk3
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
  have hM : ((OneFactorizations.regs (2 * n + 1) (2 * k)).card : ℝ) ≤ (1 + σ) * mkMain (2 * n + 1) k :=
    hmk k (by omega) hkb
  have htw := twin_le (N := 2 * n + 1) (k := k) (C := C) (δ := δ) hk3 h1000 hδ0 hδ2 hCd (by
    have := hatn k hk3 hkb
    convert this)
  have hsecond := ratio_le hk3 hn hσ hK herr her hlim htail hC2k hB hIk0 hIk (Nat.cast_nonneg _) hM htw
  have hfirst : Real.exp (-σ) ≤ ((facts (2 * n + 1) k).card : ℝ) / Xk n k := by
    have f1 := (SmallDeg.facts_bounds hK k le_rfl).1
    have f2 := (SmallDeg.mean_bounds hK (le_refl k)).2
    have hA : (0 : ℝ) < (OneFactorizations.regs (2 * n + 1) 2).card := card_twoFactors_pos hn
    have f3 := (SmallDeg.mean_bounds hK (le_refl k)).1
    have hX0 : 0 < Xk n k := lt_of_lt_of_le (by positivity) f3
    rw [le_div_iff₀ hX0]
    refine (mul_le_mul_of_nonneg_left f2 (Real.exp_pos _).le).trans (le_trans ?_ f1)
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    linarith
  rw [emu_eq hkn]
  refine le_trans ?_ hgσ
  simp only [hg]
  linarith

end TwoFactorizations
