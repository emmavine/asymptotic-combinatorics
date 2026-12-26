module

public import Variance.Rate.Steps
public import LatinSeq.MeanUpper.Main

@[expose] public section

/-!
# `StepMeanUpper`

The proof of `LatinSeq.MeanUpper.stepMeanUpper`, whose error `D (n⁻² + j^(-3/2))` is kept.
-/

namespace Variance.Rate

open Finset Equiv Filter LatinSeq LatinSeq.Moments LatinSeq.MeanUpper
open scoped Classical Topology

noncomputable section

theorem stepMeanUpper : Rate.StepMeanUpper := by
  intro ie nt cv zf tpl tv dm
  obtain ⟨η, hη, L₀, CZ, zf⟩ := zf
  obtain ⟨Ld, dm⟩ := dm
  obtain ⟨CD, dm⟩ := dm Ld le_rfl
  refine ⟨L₀, fun L hL => ?_⟩
  have zfL := zf L hL
  obtain ⟨m, v, w, H, hcyc, hex, CT, tp⟩ := tpl L
  have e1 : ∀ a, 1 ≤ (H a).card := by
    intro a
    obtain ⟨q, hq, x, y, h⟩ := hcyc a
    exact card_pos.2 ⟨_, (h ⟨0, by omega⟩).1⟩
  choose Dv hDv0 hDv using fun a => cv (v a) (w a) (H a) (hex a)
  choose Cs hCs0 hCs using fun a => mean_shift ie (hex a)
  obtain ⟨CN, nt⟩ := nt (1 / 2) (by norm_num) 4
  obtain ⟨CV, hCV0, tv⟩ := tv L
  have X20 : 0 ≤ ∑ a, |CT| ^ 2 * Dv a := sum_nonneg fun a _ => mul_nonneg (by positivity) (hDv0 a)
  have X40 : 0 ≤ ∑ a, |CT| ^ 4 * Cw (H a) := sum_nonneg fun a _ => mul_nonneg (by positivity) (Cw_nonneg _)
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = |CN| + 72 * (m * ∑ a, |CT| ^ 2 * Dv a) +
    81 * ((m : ℝ) ^ 3 * ∑ a, |CT| ^ 4 * Cw (H a)) := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = Real.sqrt (2 * C1) := ⟨_, rfl⟩
  have c'0 : 0 ≤ c' := hc' ▸ Real.sqrt_nonneg _
  refine ⟨|CZ| + CV + 2 * c', by positivity, ?_⟩
  obtain ⟨N1, hN1⟩ := exists_nat_ge (max |CD| (max (3 * ∑ a, |CT| * Cs a) (4 * c')))
  filter_upwards [zfL, tp, eventually_all.2 hDv, eventually_all.2 hCs, nt, tv, dm,
    tendsto_bsize.eventually_ge_atTop (max 3 N1), eventually_ge_atTop (max N1 (32 * ∑ a, (H a).card))]
    with n zfL tp hDv hCs nt tv dm hb hn j hbj hjn4
  change _ ≤ _ + (|CZ| + CV + 2 * c') * (((n : ℝ) ^ 2)⁻¹ + sj j)
  have hj3 : 3 ≤ j := (le_max_left _ _).trans (hb.trans hbj)
  have hjN1 : (N1 : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans (hb.trans hbj)
  have hnN1 : (N1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hjn : j ≤ n := by omega
  have hj1 : 1 ≤ j := by omega
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨κ, c, hc, hP⟩ := tp j hbj hjn
  have hcT : ∀ a, |c a| * sz n j (H a) ≤ |CT| := by
    intro a
    rw [sz, ← mul_div_assoc, div_le_iff₀ hn0, ← mul_assoc]
    exact (hc a).trans (mul_le_mul_of_nonneg_right (le_abs_self CT) hn0.le)
  have hlin := taylor_lin H c hjn hP
  have shift := shift_le H c hj1 hcT hCs0 (fun a => hCs a j hbj hjn)
    ((le_max_left _ (4 * c')).trans ((le_max_right _ _).trans (hN1.trans hjN1)))
  have hn32 : ∀ a, 32 * (H a).card ≤ n := by
    intro a
    have h1 : (H a).card ≤ ∑ a, (H a).card := single_le_sum (f := fun a => (H a).card) (fun _ _ => Nat.zero_le _)
      (mem_univ a)
    have h2 := (le_max_right N1 _).trans hn
    omega
  have prob := exc_prob H c (by omega : 2 ≤ j) (by omega : 4 * j ≤ n) hcT hex e1 hn32 shift hDv0
    (fun a => hDv a (j - 1) (by omega) (by omega)) (abs_nonneg CN)
    ((nt (j - 1) (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  rw [← hC1] at prob
  have hrel : relVar n (n + 1 - j) ≤ 1 := by
    refine (dm (n + 1 - j) (by omega) (by omega)).1.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have : CD ≤ n := (le_abs_self CD).trans ((le_max_left _ _).trans (hN1.trans hnN1))
    exact this.trans (le_self_pow₀ hn1 (by norm_num))
  have νs := nuE_le H c hj1 hjn C10 hrel prob
  rw [← hc'] at νs
  have ν0 := nuE_nonneg H c hj1 hjn
  have key := mean_split H c hj1 hjn hlin fun G hG hN => (zfL j hbj hjn G hG hN).2
  set s : ℝ := ((n : ℝ) ^ 2)⁻¹ + sj j with hs
  have sj0 := sj_nonneg j
  have n20 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ := by positivity
  have νh : nuE H c n j ≤ 1 / 2 := by
    refine νs.trans ?_
    have h1 : s ≤ 2 * (j : ℝ)⁻¹ := by
      have a1 : ((n : ℝ) ^ 2)⁻¹ ≤ (j : ℝ)⁻¹ := by
        refine inv_anti₀ hj0 ?_
        have : (j : ℝ) ≤ n := by exact_mod_cast hjn
        nlinarith
      have := sj_le hj1
      rw [hs]; linarith
    have h2 : 4 * c' ≤ j :=
      (le_max_right (3 * ∑ a, |CT| * Cs a) (4 * c')).trans ((le_max_right _ _).trans (hN1.trans hjN1))
    refine (mul_le_mul_of_nonneg_left h1 c'0).trans ?_
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hj0]
    linarith
  have fin := log_bound (zbar_pos hj1 hjn)
    (mul_pos (by exact_mod_cast n.factorial_pos) (pow_pos (pdens_pos hj1 hjn) _)) key ν0 νh
  refine fin.trans ?_
  have f1 : CZ * ((n : ℝ) ^ 4)⁻¹ ≤ |CZ| * s := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self CZ) (by positivity)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have : ((n : ℝ) ^ 4)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by norm_num))
    linarith
  have f2 : (EL n j fun G => (Ptaylor L n j G - EL n j (Ptaylor L n j)) ^ 2) ≤ CV * s := by
    have VV : (EL n j fun G => (Ptaylor L n j G - EL n j (Ptaylor L n j)) ^ 2) ≤ CV * ((j : ℝ)⁻¹) ^ 3 := tv j hbj hjn
    refine VV.trans (mul_le_mul_of_nonneg_left ?_ hCV0)
    rw [← sj_sq hj1]
    have : sj j ≤ 1 := (sj_le hj1).trans (inv_le_one_of_one_le₀ hj1r)
    nlinarith
  have e : EL n j (Ptaylor L n j) = Emu n j (Ptaylor L n j) := rfl
  rw [← e]
  linarith

end

end Variance.Rate
