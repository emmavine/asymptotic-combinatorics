module

public import OneFactorizations.SmallBlocks.Moments

@[expose] public section

/-!
# Concentration for a small number of colours
-/

namespace OneFactorizations.SmallBlocks

open Finset Equiv Filter OneFactorizations OneFactorizations.Common
open scoped Classical Topology

noncomputable section

/-! ## The scale `a = N^(1/200)` -/

def As (n : ℕ) : ℝ := ((2 * n : ℕ) : ℝ) ^ ((1 : ℝ) / 200)

lemma As_nonneg (n : ℕ) : 0 ≤ As n := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma As_pow (n : ℕ) : As n ^ 200 = ((2 * n : ℕ) : ℝ) := by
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
    c * As n ^ p / ((2 * n : ℕ) : ℝ) ≤ c / As n := by
  have h0 : 0 < As n := by linarith
  rw [← As_pow n, div_le_div_iff₀ (by positivity) h0, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega)) hc

/-! ## Stirling for odd double factorials -/

def rS (m : ℕ) : ℝ := ((2 * m - 1).doubleFactorial : ℝ) / (Real.sqrt 2 * (2 * m / Real.exp 1) ^ m)

lemma dfact_eq {m : ℕ} (hm : 0 < m) :
    ((2 * m - 1).doubleFactorial : ℝ) = rS m * Real.sqrt 2 * (2 * m / Real.exp 1) ^ m := by
  have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h : (0 : ℝ) < Real.sqrt 2 * (2 * m / Real.exp 1) ^ m := by positivity
  rw [mul_assoc]
  unfold rS
  rw [div_mul_cancel₀ _ h.ne']

lemma rS_eq {m : ℕ} (hm : 0 < m) :
    rS m = Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m := by
  have h1 : (2 * m).factorial = (2 ^ m * m.factorial) * (2 * m - 1).doubleFactorial := by
    have e : 2 * m - 1 + 1 = 2 * m := by omega
    have := Nat.factorial_eq_mul_doubleFactorial (2 * m - 1)
    rw [e, Nat.doubleFactorial_two_mul] at this
    exact this
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2 : ((2 * m - 1).doubleFactorial : ℝ)
      = ((2 * m).factorial : ℝ) / (2 ^ m * m.factorial) := by
    rw [h1]; push_cast
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have s4 : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (2 * m) := by
    rw [← Real.sqrt_mul (by norm_num)]; push_cast; ring_nf
  unfold rS Stirling.stirlingSeq
  rw [h2, s4]
  have e1 : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m)
      = (2 * m / Real.exp 1) ^ m * (2 * m / Real.exp 1) ^ m := by
    rw [two_mul, pow_add]; push_cast; ring
  have e2 : (2 * (m : ℝ) / Real.exp 1) ^ m = 2 ^ m * ((m : ℝ) / Real.exp 1) ^ m := by
    rw [← mul_pow]; ring
  rw [e1, e2]
  have h3 : (0 : ℝ) < Real.sqrt (2 * m) := by positivity
  have h4 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h5 : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  have h6 : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma log_stirling_le {m : ℕ} (hm : 0 < m) : ∀ d,
    Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + d))
      ≤ 1 / 12 * (1 / (m : ℝ) - 1 / ((m + d : ℕ) : ℝ)) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Stirling.log_stirlingSeq_sdiff_le (m + d)
    have h0 : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + d)
    have e : (1 : ℝ) / (12 * ((m + d : ℕ) : ℝ) * (((m + d : ℕ) : ℝ) + 1))
        = 1 / 12 * (1 / ((m + d : ℕ) : ℝ) - 1 / (((m + d : ℕ) : ℝ) + 1)) := by
      field_simp; ring
    rw [e] at h
    have e2 : ((m + (d + 1) : ℕ) : ℝ) = ((m + d : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e2, ← add_assoc m d 1]
    linarith

lemma rS_bounds {m : ℕ} (hm : 0 < m) : Real.exp (-(1 / (24 * (m : ℝ)))) ≤ rS m ∧ rS m ≤ 1 := by
  have pos : ∀ j, 0 < j → 0 < Stirling.stirlingSeq j := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact Stirling.stirlingSeq'_pos i
  have p1 := pos m hm
  have p2 := pos (2 * m) (by omega)
  rw [rS_eq hm]
  constructor
  · have h := log_stirling_le hm m
    rw [← two_mul] at h
    have e : (1 : ℝ) / 12 * (1 / (m : ℝ) - 1 / ((2 * m : ℕ) : ℝ)) = 1 / (24 * m) := by
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast; field_simp; ring
    rw [e] at h
    rw [← Real.exp_log (div_pos p2 p1), Real.log_div p2.ne' p1.ne']
    exact Real.exp_le_exp.2 (by linarith)
  · rw [div_le_one p1]
    have := Stirling.stirlingSeq'_antitone (show m - 1 ≤ 2 * m - 1 by omega)
    simp only [Function.comp, Nat.succ_eq_add_one] at this
    rwa [show m - 1 + 1 = m by omega, show 2 * m - 1 + 1 = 2 * m by omega] at this

/-! ## The sparse formula, uniformly in the degree -/

def mkMain (n k : ℕ) : ℝ :=
  ((2 * n * k - 1).doubleFactorial : ℝ) / (k.factorial : ℝ) ^ (2 * n) *
    Real.exp (-(((k : ℝ) ^ 2 - 1) / 4))

lemma mkMain_pos (n k : ℕ) : 0 < mkMain n k := by
  have h1 : (0 : ℝ) < ((2 * n * k - 1).doubleFactorial : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos _
  have h2 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  unfold mkMain
  positivity

lemma mckay_uniform (mw : McKayWormald) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n in atTop, ∀ k, 1 ≤ k → k ≤ 2 * bsize n →
      ((regs (2 * n) k).card : ℝ) ≤ (1 + τ) * mkMain n k := by
  have hmax : ∀ n : ℕ, ∃ w ∈ Icc 1 (max 1 (2 * bsize n)), ∀ k ∈ Icc 1 (max 1 (2 * bsize n)),
      ((regs (2 * n) k).card : ℝ) / mkMain n k ≤ ((regs (2 * n) w).card : ℝ) / mkMain n w :=
    fun n => exists_max_image _ _ ⟨1, mem_Icc.2 ⟨le_rfl, le_max_left _ _⟩⟩
  choose w hw hwmax using hmax
  have h3 : Tendsto (fun n => ((w n : ℝ) ^ 3) / (2 * n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (tendsto_As.const_div_atTop (27 : ℝ))
    filter_upwards [tendsto_As.eventually_ge_atTop 1] with n ha
    have h1 : (w n : ℝ) ≤ 3 * As n := by
      have h := (mem_Icc.1 (hw n)).2
      have h' : (w n : ℝ) ≤ max 1 (2 * (bsize n : ℝ)) := by exact_mod_cast h
      refine h'.trans (max_le (by linarith) ?_)
      linarith [bsize_le_As n]
    have h2 : (w n : ℝ) ^ 3 ≤ 27 * As n ^ 3 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
      linarith [show (3 * As n) ^ 3 = 27 * As n ^ 3 by ring]
    have e : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    exact (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)).trans
      (pow_div_le (by norm_num) ha (by norm_num))
  have h := mw w (Eventually.of_forall fun n => (mem_Icc.1 (hw n)).1) h3
  filter_upwards [h.eventually_le_const (show (1 : ℝ) < 1 + τ by linarith)] with n hn k hk1 hk2
  have hk : k ∈ Icc 1 (max 1 (2 * bsize n)) := mem_Icc.2 ⟨hk1, hk2.trans (le_max_right _ _)⟩
  have := (hwmax n k hk).trans hn
  rwa [div_le_iff₀ (mkMain_pos n k)] at this

/-! ## The main term -/

def target (n k : ℕ) : ℝ :=
  (k.factorial : ℝ) ^ (2 * n) *
    (((2 * n : ℕ) : ℝ) / (Real.exp 1 * k)) ^ (((2 * n : ℕ) : ℝ) * k / 2) *
    (2 : ℝ) ^ ((k : ℝ) - 1 / 2) *
    (1 - 1 / ((k : ℝ) - 1)) ^ (-(((k : ℝ) - 1) ^ 2 / 2))

lemma base_pos {k : ℕ} (hk : 3 ≤ k) : 0 < 1 - 1 / ((k : ℝ) - 1) := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have : (1 : ℝ) / ((k : ℝ) - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma target_pos {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k) : 0 < target n k := by
  have h1 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have h3 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold target
  exact mul_pos (mul_pos (mul_pos (pow_pos h1 _)
    (Real.rpow_pos_of_pos (div_pos h2 (mul_pos (Real.exp_pos _) h3)) _))
    (Real.rpow_pos_of_pos two_pos _)) (Real.rpow_pos_of_pos (base_pos hk) _)

/-- `exp (1/4 - k/2) (1 - 1/(k-1))^(-(k-1)²/2) ≤ exp (1/(2(k-2)))`: the limit is `1`. -/
lemma limit_le {k : ℕ} (hk : 3 ≤ k) :
    Real.exp (1 / 4 - (k : ℝ) / 2) * (1 - 1 / ((k : ℝ) - 1)) ^ (-(((k : ℝ) - 1) ^ 2 / 2))
      ≤ Real.exp (1 / (2 * ((k : ℝ) - 2))) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos (base_pos hk), ← Real.exp_add, Real.exp_le_exp]
  set m : ℝ := (k : ℝ) - 1 with hm
  have hm2 : 2 ≤ m := by rw [hm]; linarith
  have ek : (k : ℝ) = m + 1 := by rw [hm]; ring
  have e2 : (k : ℝ) - 2 = m - 1 := by rw [hm]; ring
  rw [e2, ek]
  set x : ℝ := 1 / m with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rwa [abs_of_nonneg hx0]) 2
  rw [abs_of_nonneg hx0, sum_range_succ, sum_range_one] at h
  have h1 := (abs_le.1 h).1
  norm_num at h1
  have h2 : -Real.log (1 - x) ≤ x + x ^ 2 / 2 + x ^ 3 / (1 - x) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ m ^ 2 / 2 by positivity)
  have e3 : m ^ 2 / 2 * (x + x ^ 2 / 2 + x ^ 3 / (1 - x)) = m / 2 + 1 / 4 + 1 / (2 * (m - 1)) := by
    have hm0 : m ≠ 0 := by linarith
    have hm1 : m - 1 ≠ 0 := by intro h; linarith
    rw [hx]; field_simp; ring
  linarith

/-- `target · (McKay-Wormald) / A^{2k}` is exactly the limit expression times Stirling errors. -/
lemma main_identity {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k) :
    target n k * mkMain n k
      = rS (n * k) / rS n ^ (2 * k) * ((matchings (2 * n)).card : ℝ) ^ (2 * k) *
        ((1 - 1 / ((k : ℝ) - 1)) ^ (-(((k : ℝ) - 1) ^ 2 / 2)) *
          Real.exp (-(((k : ℝ) ^ 2 - 1) / 4))) := by
  have hA : (matchings (2 * n)).card = (2 * n - 1).doubleFactorial := by
    rw [← mOn_univ, card_mOn, card_univ, Fintype.card_fin, ite_eq_left (even_two_mul n)]
  have hk0 : 0 < k := by omega
  have hr : 0 < rS n := lt_of_lt_of_le (Real.exp_pos _) (rS_bounds hn).1
  have hf : (k.factorial : ℝ) ^ (2 * n) ≠ 0 := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  have e1 : (((2 * n : ℕ) : ℝ) / (Real.exp 1 * k)) ^ (((2 * n : ℕ) : ℝ) * k / 2)
      = (((2 * n : ℕ) : ℝ) / (Real.exp 1 * k)) ^ (n * k) := by
    rw [← Real.rpow_natCast]
    congr 1
    push_cast; ring
  have e2 : (2 : ℝ) ^ ((k : ℝ) - 1 / 2) = 2 ^ k / Real.sqrt 2 := by
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have e3 : (2 * n * k - 1) = 2 * (n * k) - 1 := by rw [mul_assoc]
  unfold target mkMain
  rw [e1, e2, e3, hA, dfact_eq (Nat.mul_pos hn hk0), dfact_eq hn]
  have key : (((2 * n : ℕ) : ℝ) / (Real.exp 1 * k)) ^ (n * k) * 2 ^ k
        * (2 * ((n * k : ℕ) : ℝ) / Real.exp 1) ^ (n * k)
      = (Real.sqrt 2 * (2 * (n : ℝ) / Real.exp 1) ^ n) ^ (2 * k) := by
    have h2 : (Real.sqrt 2) ^ (2 * k) = 2 ^ k := by
      rw [pow_mul, Real.sq_sqrt (by norm_num)]
    have h4 : ((2 * (n : ℝ) / Real.exp 1) ^ n) ^ (2 * k)
        = ((2 * (n : ℝ) / Real.exp 1) ^ 2) ^ (n * k) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    have h3 : ((2 * n : ℕ) : ℝ) / (Real.exp 1 * k) * (2 * ((n * k : ℕ) : ℝ) / Real.exp 1)
        = (2 * (n : ℝ) / Real.exp 1) ^ 2 := by
      push_cast; field_simp
    rw [mul_pow, h2, h4, ← h3, mul_pow (((2 * n : ℕ) : ℝ) / (Real.exp 1 * k))]
    ring
  have e4 : (rS n * Real.sqrt 2 * (2 * (n : ℝ) / Real.exp 1) ^ n) ^ (2 * k)
      = rS n ^ (2 * k) * (Real.sqrt 2 * (2 * (n : ℝ) / Real.exp 1) ^ n) ^ (2 * k) := by
    rw [mul_assoc, mul_pow]
  rw [e4, ← key]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hr' : rS n ^ (2 * k) ≠ 0 := pow_ne_zero _ hr.ne'
  generalize (((2 * n : ℕ) : ℝ) / (Real.exp 1 * k)) ^ (n * k) = P
  generalize (2 * ((n * k : ℕ) : ℝ) / Real.exp 1) ^ (n * k) = Q
  generalize rS n ^ (2 * k) = R at hr' ⊢
  generalize (k.factorial : ℝ) ^ (2 * n) = F at hf ⊢
  field_simp

/-! ## The moments -/

lemma emu_eq {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2 * n - 1) :
    Emu (2 * n) k (fun G => (ff (2 * n) k G - 1) ^ 2)
      = ((twin (2 * n) k).card : ℝ) * (regs (2 * n) k).card / Xk n k ^ 2
        - 2 * (((facts (2 * n) k).card : ℝ) / Xk n k) + 1 := by
  have hM : ((regs (2 * n) k).card : ℝ) ≠ 0 := by
    exact_mod_cast (Entropy.card_regs_pos hn hk).ne'
  have hP : Pz (2 * n) k ≠ 0 := (Pz_pos hn hk).ne'
  have h1 : ∑ G ∈ regs (2 * n) k, (Col k G : ℝ) = (facts (2 * n) k).card := by
    exact_mod_cast sum_col (N := 2 * n) (k := k)
  have h2 : ∑ G ∈ regs (2 * n) k, (Col k G : ℝ) ^ 2 = (twin (2 * n) k).card := by
    exact_mod_cast sum_col_sq (N := 2 * n) (k := k)
  have h3 : ∑ G ∈ regs (2 * n) k, (ff (2 * n) k G - 1) ^ 2
      = ((twin (2 * n) k).card : ℝ) / Pz (2 * n) k ^ 2
        - 2 * ((facts (2 * n) k).card : ℝ) / Pz (2 * n) k + (regs (2 * n) k).card := by
    rw [← h1, ← h2, sum_div, mul_sum, sum_div, card_eq_sum_ones, Nat.cast_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun G _ => ?_
    unfold ff
    rw [Nat.cast_one]
    ring
  unfold Emu Xk
  rw [h3]
  field_simp

/-- The error `err` of the typical cells. -/
def errT (n k : ℕ) (δ : ℝ) : ℝ := (k : ℝ) ^ 2 * (δ + (k : ℝ) ^ 2 / (2 * n : ℕ)
  + 8 * k * (k ^ 2 + 1) / (2 * n : ℕ) + 4 * (k : ℝ) ^ 3 / (2 * n : ℕ))

lemma twin_le {n k : ℕ} {C δ : ℝ} (hk : 2 ≤ k)
    (hN : 16 * (k : ℝ) * (k ^ 2 + 1) ≤ (2 * n : ℕ)) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hC : C * ((2 * n : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ)
    (hat : ∑ π ∈ univ.filter (fun π : Fin (2 * n) → Perm (Fin k) => Atypical C π), gaussW π ≤
      Real.exp (-(((2 * n : ℕ) : ℝ) ^ (1 / 10 : ℝ))) * Ik (2 * n) k) :
    ((twin (2 * n) k).card : ℝ) ≤
      (Real.exp (-((k : ℝ) ^ 2 / 4) + errT n k δ)
        + Real.exp (-(((2 * n : ℕ) : ℝ) ^ (1 / 10 : ℝ)))) * Ik (2 * n) k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ((twin (2 * n) k).card : ℝ)
      ≤ ∑ π : Fin (2 * n) → Perm (Fin k), ((GoodM π).card : ℝ) := by
    exact_mod_cast card_twin_le (2 * n) k
  have hW : ∀ π : Fin (2 * n) → Perm (Fin k), 0 ≤ gaussW π := fun π => by
    rw [← card_Om_cells]; positivity
  have hG : ∀ π : Fin (2 * n) → Perm (Fin k), ((GoodM π).card : ℝ) ≤ gaussW π := fun π => by
    rw [← card_Om_cells]; exact_mod_cast card_filter_le _ _
  rw [← sum_filter_add_sum_filter_not univ
    (fun π : Fin (2 * n) → Perm (Fin k) => Atypical C π)] at h1
  have a1 := (sum_le_sum (s := univ.filter fun π : Fin (2 * n) → Perm (Fin k) => Atypical C π)
    fun π _ => hG π).trans hat
  have a2 : ∑ π ∈ univ.filter (fun π : Fin (2 * n) → Perm (Fin k) => ¬ Atypical C π),
      ((GoodM π).card : ℝ)
        ≤ Real.exp (-((k : ℝ) ^ 2 / 4) + errT n k δ) * Ik (2 * n) k := by
    have a3 : ∀ π ∈ univ.filter (fun π : Fin (2 * n) → Perm (Fin k) => ¬ Atypical C π),
        ((GoodM π).card : ℝ) ≤ Real.exp (-((k : ℝ) ^ 2 / 4) + errT n k δ) * gaussW π := by
      intro π hπ
      have hπ' := (mem_filter.1 hπ).2
      unfold Atypical at hπ'
      rw [not_or] at hπ'
      obtain ⟨t1, t2⟩ := hπ'
      refine good_le π hk hN hδ0 hδ (fun i j => ?_) (fun i i' j j' hi hj => ?_)
      · have := le_of_not_gt fun h => t1 ⟨i, j, h⟩
        exact this.trans (mul_le_mul_of_nonneg_right hC (by positivity))
      · have := le_of_not_gt fun h => t2 ⟨i, i', j, j', hi, hj, h⟩
        have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
        have h4 := (abs_le.1 (this.trans (mul_le_mul_of_nonneg_right hC
          (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hk1))))).1
        linarith
    refine (sum_le_sum a3).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun π _ _ => hW π
  rw [add_mul]
  linarith

/-! ## `stepSmallBlock` -/

set_option maxHeartbeats 2000000 in
-- one long assembly of explicit estimates

theorem stepSmallBlock : StepSmallBlock := by
  intro mw gauss ε hε
  obtain ⟨hI, C, hat⟩ := gauss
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
  obtain ⟨k1, hk1⟩ := exists_nat_ge (1 / σ)
  refine ⟨k1 + 3, ?_⟩
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hexp : ∀ᶠ n in atTop, Real.exp (-As n) ≤ σ :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_As).eventually_le_const hσ
  filter_upwards [hI σ hσ, hat, mckay_uniform mw hσ, tendsto_As.eventually_ge_atTop 4,
    ev_const_div (4 * C' + 1000) hσ, ev_const_div 180 hσ, ev_const_div 1 hσ,
    ev_const_div (2 * C') one_pos, hexp, eventually_gt_atTop 0]
    with n hIn hatn hmk ha4 e1 e2 e3 e4 e5 hn k hk0 hkb
  have hk3 : 3 ≤ k := by omega
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have ha1 : 1 ≤ As n := by linarith
  have ha0 : 0 < As n := by linarith
  have hka : (k : ℝ) ≤ 2 * As n := by
    have h : (k : ℝ) ≤ 2 * (bsize n : ℝ) := by exact_mod_cast hkb
    linarith [bsize_le_As n]
  have hN : ((2 * n : ℕ) : ℝ) = As n ^ 200 := (As_pow n).symm
  have hbig : ∀ p, 1 ≤ p → p ≤ 200 → 4 ^ (p - 1) * As n ≤ ((2 * n : ℕ) : ℝ) := by
    intro p hp hp'
    rw [hN]
    have h1 : (4 : ℝ) ^ (p - 1) ≤ As n ^ (p - 1) := pow_le_pow_left₀ (by norm_num) ha4 _
    have h2 := mul_le_mul_of_nonneg_right h1 ha0.le
    rw [← pow_succ, show p - 1 + 1 = p by omega] at h2
    exact h2.trans (pow_le_pow_right₀ ha1 hp')
  have hk2a : (k : ℝ) ^ 2 ≤ 4 * As n ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hka 2
    linarith [show (2 * As n) ^ 2 = 4 * As n ^ 2 by ring]
  have hk3a : (k : ℝ) ^ 3 ≤ 8 * As n ^ 3 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hka 3
    linarith [show (2 * As n) ^ 3 = 8 * As n ^ 3 by ring]
  have ha3 : As n ≤ As n ^ 3 := le_self_pow₀ ha1 (by norm_num)
  have ha30 : 0 ≤ As n ^ 3 := by positivity
  have h16 : 16 * (k : ℝ) * (k ^ 2 + 1) ≤ ((2 * n : ℕ) : ℝ) := by
    have h1 : 16 * (k : ℝ) * (k ^ 2 + 1) ≤ 160 * As n ^ 3 := by
      have e : 16 * (k : ℝ) * (k ^ 2 + 1) = 16 * k ^ 3 + 16 * k := by ring
      rw [e]
      linarith
    have h2 : (160 : ℝ) * As n ^ 3 ≤ As n ^ 4 * As n ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ ha30
      have := pow_le_pow_left₀ (by norm_num) ha4 4
      linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
    rw [← pow_add] at h2
    rw [hN]
    exact h1.trans (h2.trans (pow_le_pow_right₀ ha1 (by norm_num)))
  set δ := C' * (As n ^ 20)⁻¹ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hinv : (As n ^ 20)⁻¹ ≤ (As n)⁻¹ := inv_anti₀ ha0 (le_self_pow₀ ha1 (by norm_num))
  have hδ2 : δ ≤ 1 / 2 := by
    have h1 : δ ≤ C' / As n := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv hC'0
    have h2 : 2 * C' / As n = 2 * (C' / As n) := by ring
    linarith
  have h20 : As n ^ 20 = ((2 * n : ℕ) : ℝ) ^ (1 / 10 : ℝ) := by
    unfold As
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hCd : C * ((2 * n : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) ≤ δ := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), ← h20, hδ]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hkK : k ≤ 2 * bsize n := hkb
  have hK : 8 * (2 * bsize n + 1) ≤ 2 * n := by
    have h1 : (8 : ℝ) * (2 * (bsize n : ℝ) + 1) ≤ ((2 * n : ℕ) : ℝ) := by
      have h2 := hbig 4 (by norm_num) (by norm_num)
      have h3 := bsize_le_As n
      norm_num at h2
      push_cast
      linarith
    exact_mod_cast h1
  have hk2n : k ≤ 2 * n - 1 := by omega
  -- the error terms
  have herr : errT n k δ ≤ σ := by
    refine le_trans ?_ e1
    have a1 : (k : ℝ) ^ 2 * δ ≤ 4 * C' / As n := by
      have h1 : (k : ℝ) ^ 2 * δ ≤ 4 * As n ^ 2 * (C' * (As n ^ 3)⁻¹) := by
        refine mul_le_mul hk2a ?_ hδ0 (by positivity)
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (pow_le_pow_right₀ ha1 (by norm_num))) hC'0
      refine h1.trans_eq ?_
      field_simp
    have a2 : (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 / (2 * n : ℕ) + 8 * k * (k ^ 2 + 1) / (2 * n : ℕ)
        + 4 * (k : ℝ) ^ 3 / (2 * n : ℕ)) ≤ 1000 / As n := by
      refine le_trans ?_ (pow_div_le (n := n) (p := 5) (c := 1000) (by norm_num) ha1 (by norm_num))
      rw [← add_div, ← add_div, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h1 : (k : ℝ) ^ 2 + 8 * k * (k ^ 2 + 1) + 4 * (k : ℝ) ^ 3 ≤ 180 * As n ^ 3 := by
        have e : (k : ℝ) ^ 2 + 8 * k * (k ^ 2 + 1) + 4 * (k : ℝ) ^ 3
            = k ^ 2 + 12 * k ^ 3 + 8 * k := by ring
        have h2 : As n ^ 2 ≤ As n ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
        rw [e]
        linarith
      have h2 := mul_le_mul hk2a h1 (by positivity) (by positivity)
      refine h2.trans ?_
      have e : 4 * As n ^ 2 * (180 * As n ^ 3) = 720 * As n ^ 5 := by ring
      rw [e]
      have : (0 : ℝ) ≤ As n ^ 5 := by positivity
      linarith
    unfold errT
    have e : (4 * C' + 1000) / As n = 4 * C' / As n + 1000 / As n := by ring
    rw [e, add_assoc δ, add_assoc δ, mul_add]
    exact add_le_add a1 a2
  have her : 2 * (k : ℝ) * er n (2 * bsize n) ≤ σ := by
    refine le_trans ?_ e2
    refine le_trans ?_ (pow_div_le (n := n) (p := 3) (c := 180) (by norm_num) ha1 (by norm_num))
    unfold er
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h1 : (((2 * bsize n : ℕ) : ℝ) + 1) ^ 2 ≤ (3 * As n) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have := bsize_le_As n
      push_cast
      linarith
    have h2 := mul_le_mul (show 2 * (k : ℝ) ≤ 4 * As n by linarith)
      (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 5 by norm_num)) (by positivity)
      (by positivity)
    exact h2.trans_eq (by ring)
  have hst : (k : ℝ) / (12 * n) ≤ σ := by
    refine le_trans ?_ e3
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 := hbig 3 (by norm_num) (by norm_num)
    norm_num at h2
    have h3 : As n ^ 2 ≤ n := by
      have h4 : As n ^ 2 * 16 ≤ As n ^ 200 := by
        have h5 : (16 : ℝ) ≤ As n ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num) ha4 2
          linarith [show (4 : ℝ) ^ 2 = 16 by norm_num]
        have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (As n))
        rw [← pow_add] at h6
        exact h6.trans (pow_le_pow_right₀ ha1 (by norm_num))
      rw [As_pow] at h4
      push_cast at h4
      linarith only [h4, sq_nonneg (As n)]
    rw [div_le_div_iff₀ (by positivity) ha0]
    have h4 := mul_le_mul_of_nonneg_right hka ha0.le
    have h5 : 2 * As n * As n = 2 * As n ^ 2 := by ring
    linarith only [h3, h4, h5, hn']
  have htail : Real.exp ((k : ℝ) ^ 2 / 4 - ((2 * n : ℕ) : ℝ) ^ (1 / 10 : ℝ)) ≤ σ := by
    refine le_trans (Real.exp_le_exp.2 ?_) e5
    rw [← h20]
    have h1 : 2 * As n ^ 2 ≤ As n ^ 20 := by
      have h5 : (2 : ℝ) ≤ As n ^ 18 := by
        exact (show (2 : ℝ) ≤ As n by linarith).trans (le_self_pow₀ ha1 (by norm_num))
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (As n))
      rwa [← pow_add] at h6
    have h2 : As n ≤ As n ^ 2 := le_self_pow₀ ha1 (by norm_num)
    linarith
  -- assembly
  have hA : (0 : ℝ) < (matchings (2 * n)).card := by
    exact_mod_cast Entropy.card_matchings_pos hn
  set A : ℝ := ((matchings (2 * n)).card : ℝ) with hAdef
  set ρ := er n (2 * bsize n) with hρ
  set low : ℝ := A ^ k * Real.exp (-((k : ℝ) * (k - 1) / 4) - k * ρ) with hlow
  have hlow0 : 0 < low := by positivity
  have hX : low ≤ Xk n k := Xk_lower hn hK hkK
  have hX0 : 0 < Xk n k := lt_of_lt_of_le hlow0 hX
  have hfirst : Real.exp (-σ) ≤ ((facts (2 * n) k).card : ℝ) / Xk n k :=
    le_trans (Real.exp_le_exp.2 (neg_le_neg her)) (facts_div_Xk hn hK hkK)
  have hIk : Ik (2 * n) k ≤ (1 + σ) * target n k := by
    have h := hIn k hk3 hkb
    change |Ik (2 * n) k / target n k - 1| ≤ σ at h
    have h' := (abs_le.1 h).2
    have ht := target_pos hn hk3
    rw [← div_le_iff₀ ht]
    linarith
  have hM : ((regs (2 * n) k).card : ℝ) ≤ (1 + σ) * mkMain n k := hmk k (by omega) hkb
  have htw := twin_le (n := n) (k := k) (C := C) (δ := δ) (by omega) h16 hδ0 hδ2 hCd
    (hatn k hk3 hkb)
  set X2 : ℝ := Real.exp (-((k : ℝ) ^ 2 / 4) + errT n k δ)
    + Real.exp (-(((2 * n : ℕ) : ℝ) ^ (1 / 10 : ℝ))) with hX2
  have hX20 : 0 ≤ X2 := by positivity
  have ht := target_pos hn hk3
  have hmk0 := mkMain_pos n k
  have hnum : ((twin (2 * n) k).card : ℝ) * (regs (2 * n) k).card
      ≤ (1 + σ) ^ 2 * X2 * (target n k * mkMain n k) := by
    have h1 := htw.trans (mul_le_mul_of_nonneg_left hIk hX20)
    have h2 := mul_le_mul h1 hM (Nat.cast_nonneg _)
      (mul_nonneg hX20 (mul_nonneg (by linarith) ht.le))
    exact h2.trans_eq (by ring)
  have hsecond : ((twin (2 * n) k).card : ℝ) * (regs (2 * n) k).card / Xk n k ^ 2
      ≤ (1 + σ) ^ 2 * (Real.exp σ + σ) * Real.exp σ * Real.exp σ * Real.exp σ := by
    set P : ℝ := (1 - 1 / ((k : ℝ) - 1)) ^ (-(((k : ℝ) - 1) ^ 2 / 2)) with hP
    have hP0 : 0 < P := Real.rpow_pos_of_pos (base_pos hk3) _
    set R : ℝ := rS (n * k) / rS n ^ (2 * k) with hR
    have hR0 : 0 ≤ R := div_nonneg (le_trans (Real.exp_pos _).le
      (rS_bounds (Nat.mul_pos hn (by omega))).1)
      (pow_nonneg (le_trans (Real.exp_pos _).le (rS_bounds hn).1) _)
    have hR1 : R ≤ Real.exp σ := by
      have h1 := (rS_bounds (Nat.mul_pos hn (show 0 < k by omega))).2
      have h2 := pow_le_pow_left₀ (Real.exp_pos _).le (rS_bounds hn).1 (2 * k)
      have h3 : R ≤ 1 / Real.exp (-(1 / (24 * (n : ℝ)))) ^ (2 * k) :=
        div_le_div₀ zero_le_one h1 (pow_pos (Real.exp_pos _) _) h2
      refine h3.trans ?_
      rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg, Real.exp_le_exp]
      refine le_trans (le_of_eq ?_) hst
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast; field_simp; ring
    have hlim : Real.exp (1 / 4 - (k : ℝ) / 2) * P ≤ Real.exp σ := by
      refine (limit_le hk3).trans (Real.exp_le_exp.2 ?_)
      have h1 : (1 : ℝ) / σ ≤ 2 * ((k : ℝ) - 2) := by
        have h2 : (k1 : ℝ) + 3 ≤ k := by exact_mod_cast hk0
        linarith [(Nat.cast_nonneg k1 : (0 : ℝ) ≤ k1)]
      have h3 := one_div_le_one_div_of_le (by positivity) h1
      rwa [one_div_one_div] at h3
    have htailsum : Real.exp (errT n k δ)
        + Real.exp ((k : ℝ) ^ 2 / 4 - ((2 * n : ℕ) : ℝ) ^ (1 / 10 : ℝ))
          ≤ Real.exp σ + σ := add_le_add (Real.exp_le_exp.2 herr) htail
    have hden : low ^ 2 ≤ Xk n k ^ 2 := pow_le_pow_left₀ hlow0.le hX 2
    have key : X2 * (target n k * mkMain n k)
        = low ^ 2 * (R * (Real.exp (1 / 4 - (k : ℝ) / 2) * P) * Real.exp (2 * (k : ℝ) * ρ) *
          (Real.exp (errT n k δ)
            + Real.exp ((k : ℝ) ^ 2 / 4 - ((2 * n : ℕ) : ℝ) ^ (1 / 10 : ℝ)))) := by
      have e0 : target n k * mkMain n k
          = R * A ^ (2 * k) * (P * Real.exp (-(((k : ℝ) ^ 2 - 1) / 4))) := main_identity hn hk3
      have eA : A ^ (2 * k) = (A ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      have ex : X2 * Real.exp (-(((k : ℝ) ^ 2 - 1) / 4))
          = Real.exp (-((k : ℝ) * (k - 1) / 4) - k * ρ) ^ 2 *
            (Real.exp (1 / 4 - (k : ℝ) / 2) * Real.exp (2 * (k : ℝ) * ρ) *
              (Real.exp (errT n k δ)
                + Real.exp ((k : ℝ) ^ 2 / 4 - ((2 * n : ℕ) : ℝ) ^ (1 / 10 : ℝ)))) := by
        rw [hX2, pow_two (Real.exp _)]
        simp only [add_mul, mul_add, ← Real.exp_add]
        congr 1 <;> congr 1 <;> ring
      rw [e0, eA, hlow]
      linear_combination (R * (A ^ k) ^ 2 * P) * ex
    have h1 : X2 * (target n k * mkMain n k)
        ≤ Xk n k ^ 2 * (Real.exp σ * Real.exp σ * Real.exp σ * (Real.exp σ + σ)) := by
      rw [key]
      refine mul_le_mul hden ?_ (by positivity) (sq_nonneg _)
      refine mul_le_mul (mul_le_mul (mul_le_mul hR1 hlim (by positivity) (Real.exp_pos _).le)
        (Real.exp_le_exp.2 her) (Real.exp_pos _).le (by positivity)) htailsum
        (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine hnum.trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq ?_
    ring
  rw [emu_eq hn hk2n]
  refine le_trans ?_ hgσ
  simp only [hg]
  linarith

end

end OneFactorizations.SmallBlocks
