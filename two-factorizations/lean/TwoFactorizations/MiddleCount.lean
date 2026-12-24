module

public import TwoFactorizations.MiddleCentral

/-!
# The number of regular graphs of the even degree next to the middle, on `2n + 1` vertices

`middleCount : MiddleCount`, without hypothesis. The degree is `r = 2⌊n/2⌋ = n - s` with `s = 0` (`n` even) or `s = 1`
(`n` odd). The integral gives `√2 e^{-1/2 - s²}` times the Gaussian scale; Stirling's formula gives the same constant
for the main term. The two parities are treated together.
-/

@[expose] public section

namespace TwoFactorizations.Middle

open Finset MeasureTheory ProbabilityTheory Real Filter
open OneFactorizations (regs)
open OneFactorizations.Entropy (stirR tendsto_stirR)
open OneFactorizations.MiddleDegree
open scoped Classical Topology NNReal ENNReal

noncomputable section

/-- The distance of the degree to the middle: `0` for `n` even, `1` for `n` odd. -/
def off (n : ℕ) : ℕ := n % 2

lemma midDeg_add_off (n : ℕ) : midDeg n + off n = n := by unfold midDeg off; omega

lemma off_cases (n : ℕ) : off n = 0 ∨ off n = 1 := by unfold off; omega

lemma shift_eq (n : ℕ) : (((2 * n + 1 : ℕ) : ℝ) - 1) / 2 - (midDeg n : ℕ) = off n := by
  have h : ((midDeg n : ℕ) : ℝ) + off n = n := by exact_mod_cast midDeg_add_off n
  push_cast
  linarith

lemma tendsto_twoN : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
  tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id

/-- The ratio of the number of graphs to the Gaussian scale. -/
def Rm (n : ℕ) : ℝ :=
  (regs (2 * n + 1) (midDeg n)).card * (2 * π) ^ (2 * n + 1) /
    ((2 : ℝ) ^ ((2 * n + 1).choose 2) * Zs (2 * n + 1))

lemma norm_Rm_sub {n : ℕ} (hn : 8 ≤ n) :
    ‖(Rm n : ℂ) - 2 * Js (off n) (2 * n + 1)‖ ≤ bR (2 * n + 1) / Zs (2 * n + 1) := by
  have hN : 16 ≤ 2 * n + 1 := by omega
  have hZ := Zs_pos hN
  have hZ' : (Zs (2 * n + 1) : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have h2 : (2 : ℂ) ^ ((2 * n + 1).choose 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hr : Even ((2 * n + 1) * midDeg n) := by
    unfold midDeg; exact (even_two_mul _).mul_left _
  have hd := integral_decomp hN hr
  have h := card_regs_integral (2 * n + 1) (midDeg n)
  rw [shift_eq] at hd h
  have e : (Rm n : ℂ) - 2 * Js (off n) (2 * n + 1) =
      ((∫ θ in box (2 * n + 1), Fs (off n) θ) -
        2 * ((Zs (2 * n + 1) : ℂ) * Js (off n) (2 * n + 1))) / Zs (2 * n + 1) := by
    unfold Rm
    push_cast
    rw [h]
    field_simp
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  exact div_le_div_of_nonneg_right hd hZ.le

/-- `Rm n = √2 e^{-1/2 - s²} + o(1)`, `s = off n`. -/
lemma tendsto_Rm : Tendsto (fun n => Rm n - √2 * Real.exp (-(1 / 2) - (off n : ℝ) ^ 2)) atTop (𝓝 0) := by
  set c : ℕ → ℂ := fun s => ((Real.exp (-(1 / 2) - (s : ℝ) ^ 2) / √2 : ℝ) : ℂ) with hc
  have hJ : ∀ s : ℕ, Tendsto (fun n : ℕ => ‖Js s (2 * n + 1) - c s‖) atTop (𝓝 0) := fun s => by
    have h := ((tendsto_Js s).comp tendsto_twoN).sub_const (c s)
    rw [sub_self] at h
    exact tendsto_zero_iff_norm_tendsto_zero.1 h
  have hb := (tendsto_bR.comp tendsto_twoN).add (((hJ 0).add (hJ 1)).const_mul 2)
  rw [add_zero, mul_zero, add_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop 8] with n hn
  have h1 := norm_Rm_sub hn
  have h2 : ‖Js (off n) (2 * n + 1) - c (off n)‖ ≤
      ‖Js (0 : ℕ) (2 * n + 1) - c 0‖ + ‖Js (1 : ℕ) (2 * n + 1) - c 1‖ := by
    rcases off_cases n with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have e : 2 * c (off n) = ((√2 * Real.exp (-(1 / 2) - (off n : ℝ) ^ 2) : ℝ) : ℂ) := by
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    have h3 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have : ∀ x : ℝ, 2 * (x / √2) = √2 * x := by
      intro x
      field_simp
      rw [sq, h2, mul_comm]
    rw [hc]
    dsimp only
    rw [← this]; push_cast; ring
  rw [← Complex.norm_real]
  have e2 : ((Rm n - √2 * Real.exp (-(1 / 2) - (off n : ℝ) ^ 2) : ℝ) : ℂ) =
      ((Rm n : ℂ) - 2 * Js (off n) (2 * n + 1)) + 2 * (Js (off n) (2 * n + 1) - c (off n)) := by
    rw [Complex.ofReal_sub, ← e]; ring
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_two]
  simp only [Function.comp]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 zero_le_two)

/-! ## The main term -/

/-- The logarithm of the Gaussian scale minus that of `(q^q (1-q)^(1-q))^{nN} (2n choose r)^N`, `r = n - s`. -/
def Hs (s n : ℕ) : ℝ :=
  (n * (2 * n + 1) : ℝ) * Real.log 2 + Real.log (Zs (2 * n + 1)) - (2 * n + 1) * Real.log (2 * π)
    - (n * (2 * n + 1) : ℝ) * (((n : ℝ) - s) / (2 * n) * Real.log (((n : ℝ) - s) / (2 * n)) +
        (1 - ((n : ℝ) - s) / (2 * n)) * Real.log (1 - ((n : ℝ) - s) / (2 * n)))
    - (2 * n + 1) * Real.log ((2 * n).choose (n - s))

lemma log_centralBinom {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((2 * n).choose n) =
      2 * n * Real.log 2 - (Real.log π + Real.log n) / 2 + (stirR (2 * n) - 2 * stirR n) := by
  have h := log_choose_mid hn
  have e : 2 * (2 * n - 1).choose n = (2 * n).choose n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h2 := Nat.choose_symm_of_eq_add (show 2 * k + 1 = k + (k + 1) by ring)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.choose_succ_succ (2 * k + 1) k, Nat.succ_eq_add_one, h2]
    ring
  have hc : (0 : ℝ) < ((2 * n - 1).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2 * n - 1 by omega)
  rw [← e, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hc.ne', h]
  ring

lemma log_Zs {n : ℕ} (hn : 8 ≤ n) :
    Real.log (Zs (2 * n + 1)) =
      (2 * n + 1) / 2 * (3 * Real.log 2 + Real.log π - (Real.log 2 + Real.log n + Real.log (1 - 1 / (2 * n)))) := by
  have h : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := pi_pos
  have h2 : (0 : ℝ) < 1 - 1 / (2 * n) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have e : (((2 * n + 1 : ℕ) : ℝ) - 2) = 2 * n * (1 - 1 / (2 * n)) := by
    push_cast; field_simp; ring
  have e8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  unfold Zs
  rw [e, Real.log_pow, Real.log_sqrt (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) hp.ne', Real.log_mul (by positivity) h2.ne',
    Real.log_mul two_ne_zero (by positivity), e8]
  push_cast; ring

lemma Hs_zero {n : ℕ} (hn : 8 ≤ n) :
    Hs 0 n = -((2 * n + 1) / 2 * Real.log (1 - 1 / (2 * n)))
      - (2 * n + 1) * (stirR (2 * n) - 2 * stirR n) := by
  have h : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e1 : ((n : ℝ) - (0 : ℕ)) / (2 * n) = 1 / 2 := by push_cast; field_simp; ring
  have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have e3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  unfold Hs
  rw [e1, e2, e3, Nat.sub_zero, log_centralBinom (by omega), log_Zs hn,
    Real.log_mul two_ne_zero pi_pos.ne']
  ring

lemma Hs_one {n : ℕ} (hn : 8 ≤ n) :
    Hs 1 n = Hs 0 n -
      (2 * n + 1) / 2 * (n * Real.log (1 - 1 / ((n ^ 2 : ℕ) : ℝ)) + Real.log (1 + 1 / n) - Real.log (1 - 1 / n))
      + (2 * n + 1) * Real.log (1 + 1 / n) := by
  have h : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnp : (0 : ℝ) < n := by linarith
  have p1 : (0 : ℝ) < 1 + 1 / n := by positivity
  have p2 : (0 : ℝ) < 1 - 1 / n := by
    rw [sub_pos, div_lt_one hnp]; linarith
  have e1 : ((n : ℝ) - (0 : ℕ)) / (2 * n) = 1 / 2 := by push_cast; field_simp; ring
  have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have e3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have f1 : ((n : ℝ) - (1 : ℕ)) / (2 * n) = 1 / 2 * (1 - 1 / n) := by push_cast; field_simp
  have f2 : 1 - 1 / 2 * (1 - 1 / (n : ℝ)) = 1 / 2 * (1 + 1 / n) := by ring
  have f3 : Real.log (1 - 1 / ((n ^ 2 : ℕ) : ℝ)) = Real.log (1 + 1 / n) + Real.log (1 - 1 / n) := by
    rw [← Real.log_mul p1.ne' p2.ne']; congr 1; push_cast; field_simp; ring
  have hch : (2 * n).choose (n - 1) * (n + 1) = (2 * n).choose n * n := by
    have := Nat.choose_succ_right_eq (2 * n) (n - 1)
    rw [show n - 1 + 1 = n by omega, show 2 * n - (n - 1) = n + 1 by omega] at this
    exact this.symm
  have hc1 : (0 : ℝ) < ((2 * n).choose (n - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n - 1 ≤ 2 * n by omega)
  have hc0 : (0 : ℝ) < ((2 * n).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2 * n by omega)
  have f4 : Real.log ((2 * n).choose (n - 1)) = Real.log ((2 * n).choose n) - Real.log (1 + 1 / n) := by
    rw [eq_sub_iff_add_eq, ← Real.log_mul hc1.ne' p1.ne']
    congr 1
    have hch' : ((2 * n).choose (n - 1) : ℝ) * (n + 1) = (2 * n).choose n * n := by exact_mod_cast hch
    rw [← mul_right_cancel_iff_of_pos hnp, ← hch']
    field_simp
  unfold Hs
  rw [e1, e2, e3, f1, f2, f4, f3, Nat.sub_zero, Real.log_mul (by norm_num) p1.ne',
    Real.log_mul (by norm_num) p2.ne', e3]
  field_simp
  ring

lemma tendsto_mul_log_add : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 + 1 / n)) atTop (𝓝 1) := by
  have h := (Real.tendsto_mul_log_one_add_div_atTop 1).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact h

lemma tendsto_log_add : Tendsto (fun n : ℕ => Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1).log (by norm_num)
  simpa using h

lemma tendsto_log_sub : Tendsto (fun n : ℕ => Real.log (1 - 1 / (n : ℝ))) atTop (𝓝 0) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_sub 1).log (by norm_num)
  simpa using h

lemma tendsto_Hs_zero : Tendsto (Hs 0) atTop (𝓝 (3 / 4)) := by
  have s1 : Tendsto (fun n : ℕ => (n : ℝ) * stirR n) atTop (𝓝 (1 / 12)) := tendsto_mul_stirR
  have s2 : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) * stirR (2 * n)) atTop (𝓝 (1 / 12)) :=
    tendsto_mul_stirR.comp tendsto_two_mul
  have t1 : Tendsto stirR atTop (𝓝 0) := tendsto_stirR
  have t2 : Tendsto (fun n : ℕ => stirR (2 * n)) atTop (𝓝 0) := tendsto_stirR.comp tendsto_two_mul
  have l1 : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ) * Real.log (1 - 1 / ((2 * n : ℕ) : ℝ))) atTop (𝓝 (-1)) :=
    tendsto_mul_log.comp tendsto_two_mul
  have l2 : Tendsto (fun n : ℕ => Real.log (1 - 1 / ((2 * n : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_log_sub.comp tendsto_two_mul
  have h := (((l1.add l2).const_mul (-(1 / 2)))).sub ((s2.sub (s1.const_mul 4)).add (t2.sub (t1.const_mul 2)))
  rw [show -(1 / 2 : ℝ) * (-1 + 0) - (1 / 12 - 4 * (1 / 12) + (0 - 2 * 0)) = 3 / 4 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with n hn
  rw [Hs_zero hn]
  push_cast
  ring

lemma tendsto_Hs_one : Tendsto (Hs 1) atTop (𝓝 (3 / 4 + 1)) := by
  have a := tendsto_mul_log_add
  have b := tendsto_mul_log
  have a0 := tendsto_log_add
  have b0 := tendsto_log_sub
  have hsq : Tendsto (fun n : ℕ => n ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have c : Tendsto (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ) * Real.log (1 - 1 / ((n ^ 2 : ℕ) : ℝ))) atTop (𝓝 (-1)) :=
    tendsto_mul_log.comp hsq
  have i0 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have d : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - 1 / ((n ^ 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h := i0.mul c
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have h := (tendsto_Hs_zero.sub (((c.add a).sub b).add (((d.add a0).sub b0).const_mul (1 / 2)))).add
    ((a.const_mul 2).add a0)
  rw [show (3 / 4 : ℝ) - (-1 + 1 - -1 + 1 / 2 * (0 + 0 - 0)) + (2 * 1 + 0) = 3 / 4 + 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with n hn
  rw [Hs_one hn]
  push_cast
  ring

lemma tendsto_Hs_off : Tendsto (fun n => Hs (off n) n - (3 / 4 + (off n : ℝ) ^ 2)) atTop (𝓝 0) := by
  have h0 := (tendsto_Hs_zero.sub_const (3 / 4)).abs
  have h1 := (tendsto_Hs_one.sub_const (3 / 4 + 1)).abs
  rw [sub_self, abs_zero] at h0 h1
  have h := h0.add h1
  rw [add_zero] at h
  refine squeeze_zero_norm (fun n => ?_) h
  rw [Real.norm_eq_abs]
  rcases off_cases n with h | h <;> rw [h]
  · norm_num
  · norm_num

/-- **The number of regular graphs of the even degree next to the middle.** -/
theorem middleCount : MiddleCount := by
  unfold MiddleCount
  have hR : Tendsto (fun n => Rm n * (Real.exp (1 / 2 + (off n : ℝ) ^ 2) / √2)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (tendsto_zero_iff_norm_tendsto_zero.1 tendsto_Rm).mul_const (Real.exp (3 / 2))
    rw [zero_mul] at h
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h
    have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    have h3 : (√2 : ℝ) ≠ 0 := by positivity
    have e : Rm n * (Real.exp (1 / 2 + (off n : ℝ) ^ 2) / √2) - 1 =
        (Rm n - √2 * Real.exp (-(1 / 2) - (off n : ℝ) ^ 2)) * (Real.exp (1 / 2 + (off n : ℝ) ^ 2) / √2) := by
      have : Real.exp (-(1 / 2) - (off n : ℝ) ^ 2) * Real.exp (1 / 2 + (off n : ℝ) ^ 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      generalize Real.exp (-(1 / 2) - (off n : ℝ) ^ 2) = A at *
      generalize Real.exp (1 / 2 + (off n : ℝ) ^ 2) = B at *
      field_simp
      linear_combination (√2) * this
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (div_le_self (Real.exp_pos _).le h2).trans (Real.exp_le_exp.2 ?_)
    rcases off_cases n with h | h <;> rw [h] <;> norm_num
  have hE := (Real.continuous_exp.tendsto 0).comp tendsto_Hs_off
  rw [Real.exp_zero] at hE
  have h := hR.mul hE
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := pi_pos
  have hZ := Zs_pos (show 16 ≤ 2 * n + 1 by omega)
  have hmid : ((midDeg n : ℕ) : ℝ) = n - off n := by
    have : ((midDeg n : ℕ) : ℝ) + off n = n := by exact_mod_cast midDeg_add_off n
    linarith
  have hmid' : midDeg n = n - off n := by have := midDeg_add_off n; omega
  have hoff : (off n : ℝ) ≤ 1 := by rcases off_cases n with h | h <;> rw [h] <;> norm_num
  have hoff0 : (0 : ℝ) ≤ off n := Nat.cast_nonneg _
  set q : ℝ := ((n : ℝ) - off n) / (2 * n) with hq
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : 0 < 1 - q := by
    have : q < 1 := by rw [hq, div_lt_one (by linarith)]; linarith
    linarith
  have hch : (0 : ℝ) < ((2 * n).choose (n - off n) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n - off n ≤ 2 * n by omega)
  have a := Real.rpow_pos_of_pos hq0 q
  have b := Real.rpow_pos_of_pos hq1 (1 - q)
  have hC : (2 * n + 1).choose 2 = n * (2 * n + 1) := by
    rw [Nat.choose_two_right, show (2 * n + 1) * (2 * n + 1 - 1) = 2 * (n * (2 * n + 1)) by
      rw [Nat.add_sub_cancel]; ring, Nat.mul_div_cancel_left _ two_pos]
  -- the exponential of `Hs`
  have eH : Real.exp (Hs (off n) n) =
      (2 : ℝ) ^ (n * (2 * n + 1)) * Zs (2 * n + 1) / (2 * π) ^ (2 * n + 1) /
        (q ^ q * (1 - q) ^ (1 - q)) ^ (n * (2 * n + 1)) / ((2 * n).choose (n - off n) : ℝ) ^ (2 * n + 1) := by
    rw [← Real.exp_log (show 0 < (2 : ℝ) ^ (n * (2 * n + 1)) * Zs (2 * n + 1) / (2 * π) ^ (2 * n + 1) /
        (q ^ q * (1 - q) ^ (1 - q)) ^ (n * (2 * n + 1)) / ((2 * n).choose (n - off n) : ℝ) ^ (2 * n + 1) by
          positivity)]
    congr 1
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hZ.ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_mul a.ne' b.ne',
      Real.log_rpow hq0, Real.log_rpow hq1]
    unfold Hs
    rw [← hq]
    push_cast
    ring
  simp only [Function.comp]
  rw [Real.exp_sub, eH, hmid, ← hq, hmid', Rm, hmid', hC]
  have x1 : Real.exp (3 / 4 + (off n : ℝ) ^ 2) = Real.exp (1 / 2 + (off n : ℝ) ^ 2) * Real.exp (1 / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [x1]
  have := Real.exp_pos (1 / 2 + (off n : ℝ) ^ 2)
  have := Real.exp_pos (1 / 4)
  have : (0 : ℝ) < √2 := by positivity
  field_simp

end

end TwoFactorizations.Middle
