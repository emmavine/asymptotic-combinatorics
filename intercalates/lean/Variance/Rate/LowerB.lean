module

public import Variance.Rate.Steps
public import LatinSeq.Lower.Main

@[expose] public section

/-!
# `StepLower`, with an error `O(a^(-1/4))`, `a = n^(1/200)`

The chain of `LatinSeq/Lower/Main.lean` with `δ = a^(-1/4)`.

Origin. The comparison of consecutive degrees along the construction is in Mira, preprint hexagon:2612.02237v1, Appendix B
and Section 5.2; the losses at each degree are the same, here without a coupling.
-/

namespace Variance.Rate

open Finset Filter Equiv LatinSeq LatinSeq.Counting LatinSeq.Lower
open scoped Classical Topology

noncomputable section

/-- The excess after `b` steps. -/
theorem excess_le {t s : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 4) (s0 : 0 ≤ s) (s1 : s ≤ 1 / 2) :
    Real.exp (2 * t) / (1 - s) * s + max 0 (Real.exp (2 * t) / (1 - s) - 1) ≤ 6 * s + 8 * t := by
  have p : 0 < 1 - s := by linarith
  have e : Real.exp (2 * t) ≤ 1 + 4 * t := by
    have h := (abs_le.1 (Real.abs_exp_sub_one_le (x := 2 * t) (by rw [abs_of_nonneg (by linarith)]; linarith))).2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t)] at h; linarith
  have k : Real.exp (2 * t) / (1 - s) ≤ 1 + 8 * t + 2 * s := by
    rw [div_le_iff₀ p]
    refine e.trans ?_
    nlinarith [mul_nonneg t0 s0, mul_nonneg s0 (show (0 : ℝ) ≤ 1 / 2 - s by linarith),
      mul_nonneg t0 (show (0 : ℝ) ≤ 1 / 2 - s by linarith)]
  have m1 : Real.exp (2 * t) / (1 - s) * s ≤ 4 * s := mul_le_mul_of_nonneg_right (by linarith) s0
  have m2 : max 0 (Real.exp (2 * t) / (1 - s) - 1) ≤ 8 * t + 2 * s := max_le (by linarith) (by linarith)
  linarith

theorem stepLower : Rate.StepLower := by
  rintro ⟨C1, small⟩ ⟨C2, conc⟩
  set A1 : ℝ := max C1 0 with hA1
  set A2 : ℝ := max C2 0 with hA2
  have A10 : 0 ≤ A1 := le_max_right _ _
  have A20 : 0 ≤ A2 := le_max_right _ _
  refine ⟨1 + (360 + 12 * Real.sqrt A1 + 6 * A2 + A1), ?_⟩
  have hs : ∀ᶠ n in atTop, Real.sqrt A1 * As n ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp tendsto_As).const_mul (Real.sqrt A1)
    rw [mul_zero] at h
    exact h.eventually_le_const (by norm_num)
  filter_upwards [small, conc, eventually_b_small, eventually_gt_atTop 0, tendsto_bsize.eventually_ge_atTop 1,
    tendsto_As.eventually_ge_atTop 100, hs] with n hv0 hS0 hb hn hb1 ha hs
  obtain ⟨hK, hbd⟩ := hb
  set b := bsize n with hbdef
  have a0 : 0 < As n := by linarith
  set y : ℝ := As n ^ (-(1 / 4 : ℝ)) with hy
  have y0 : 0 < y := Real.rpow_pos_of_pos a0 _
  have y1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have y2 : y ^ 2 = As n ^ (-(1 / 2 : ℝ)) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul a0.le]; norm_num
  have y4 : y ^ 4 = (As n)⁻¹ := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul a0.le, ← Real.rpow_neg_one]; norm_num
  have y42 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one y0.le y1 (by norm_num)
  have y21 : y ^ 2 ≤ y := by rw [sq]; exact mul_le_of_le_one_left y0.le y1
  -- the second moment at degree `b`
  set v : ℝ := Emu n b fun G => (ff n b G - 1) ^ 2 with hv
  have v0 : 0 ≤ v := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have v1 : v ≤ A1 * y ^ 4 := by
    rw [y4, ← div_eq_mul_inv]
    exact hv0.trans (div_le_div_of_nonneg_right (le_max_left _ _) a0.le)
  have s1 : Real.sqrt v ≤ Real.sqrt A1 * y ^ 2 := by
    refine (Real.sqrt_le_sqrt v1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul A10, show y ^ 4 = (y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have s2 : Real.sqrt v ≤ 1 / 2 := s1.trans (by rw [y2]; exact hs)
  -- the errors of the first rows
  have er0 : 0 ≤ er n b := er_nonneg _ _
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  set t : ℝ := (b : ℝ) * er n b with ht
  have t0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) er0
  have t1 : t ≤ 18 * y ^ 4 := by
    have h := mul_er_le (n := n) (k := b) (m := 1) hn (by omega) (by linarith)
    rw [one_mul] at h
    refine h.trans ((pow_div_le (by positivity) (by linarith) (by norm_num)).trans (le_of_eq ?_))
    rw [y4]; push_cast; ring
  have t2 : t ≤ 1 / 4 := by
    refine t1.trans ?_
    rw [y4, ← div_eq_mul_inv, div_le_div_iff₀ a0 (by norm_num)]; linarith
  have ert : er n b ≤ t := le_mul_of_one_le_left er0 hbr
  -- the sum of the errors
  set S : ℝ := ∑ i ∈ Icc b (n - b), er1 n i with hS
  have S1 : S ≤ A2 * y ^ 2 := by
    rw [y2]
    exact hS0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg a0.le _))
  -- the chain
  have hbd' : b ≤ n := by omega
  have hP : 0 < Pz n b := Pz_pos hbd'
  have hR : 0 < (regs n b).card := by
    have h := zbar_pos (j := b) hb1 hbd'
    rcases Nat.eq_zero_or_pos (regs n b).card with h0 | h0
    · unfold zbar Emu at h
      rw [h0, Nat.cast_zero, div_zero] at h
      exact absurd h (lt_irrefl _)
    · exact h0
  have hexb : LatinSeq.Lower.ex n b ≤ 6 * Real.sqrt v + 8 * t := by
    have h := ex_first hn hbd' hK hv.symm (by linarith) hP hR
    rw [mul_assoc 2 (b : ℝ)] at h
    exact h.trans (excess_le t0 t2 (Real.sqrt_nonneg _) s2)
  have hM : 1 - 4 * t ≤ mass n b := by
    refine le_trans ?_ (mass_first hn hK (by linarith) (by linarith) b le_rfl)
    have h := one_add_mul_le_pow (a := -(4 * er n b)) (by linarith) b
    rw [← sub_eq_add_neg] at h
    linarith
  have htel := telescope hn (b := b) hbd
  have hmono : mass n (n - b) ≤ mass n b :=
    antitone_nat_of_succ_le (f := mass n) mass_antitone (by omega : b ≤ n - b)
  have hex0 : 0 ≤ LatinSeq.Lower.ex n (n - b) := sum_nonneg fun _ _ => le_max_left _ _
  have hfin := final_bound hn hbd' (δ := y) (v := v) y0 y1 hv.symm
  rw [← hS] at htel
  have vy : v / y ^ 2 ≤ A1 * y ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact v1.trans (le_of_eq (by ring))
  set M : ℝ := 360 + 12 * Real.sqrt A1 + 6 * A2 + A1 with hMdef
  have M0 : 0 ≤ M := by positivity
  have hle : 1 - M * y ^ 2 ≤ mass n (n - b) - (v / y ^ 2 + LatinSeq.Lower.ex n (n - b)) := by
    have t3 : t ≤ 18 * y ^ 2 := t1.trans (mul_le_mul_of_nonneg_left y42 (by norm_num))
    have e : M * y ^ 2 = 20 * (18 * y ^ 2) + 12 * (Real.sqrt A1 * y ^ 2) + 6 * (A2 * y ^ 2) + A1 * y ^ 2 := by
      rw [hMdef]; ring
    rw [e]
    linarith
  refine le_trans ?_ hfin
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (by linarith))
  have m1 := mul_le_mul_of_nonneg_left y21 M0
  have m2 : 0 ≤ y * (M * y ^ 2) := by positivity
  nlinarith

end

end Variance.Rate
