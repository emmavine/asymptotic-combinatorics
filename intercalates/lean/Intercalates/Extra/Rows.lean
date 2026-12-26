module

public import Intercalates.Statement2
public import LatinSeq.Theorem
public import LatinSeq.Counting.Few
public import LatinSeq.Main

@[expose] public section

/-!
# Theorem B(b): few rows of a random Latin square

`rowsDist ≤ tvDist + TV(seqLaw, rectangleLaw)`. The first term is `LatinSeq.theoremTVLinear`. For the second one,
a row has `n! exp(-i + O(i (i+1) / n))` possible values whatever the `i` previous rows (`reg_avoid`), so `seqLaw` is
constant on the rectangles up to a factor `exp(O(k^3 / n))`.
-/

namespace Intercalates.Extra

open Finset Equiv Filter
open Intercalates
open scoped Topology

variable {n k : ℕ}

theorem close_to_uniform (hk : k ≤ n) (hK : 8 * (k + 1) ≤ n) :
    (1 / 2) * ∑ σ : Fin k → Perm (Fin n), |LatinSeq.seqLaw n k σ - rectangleLaw n k σ| ≤
      Real.exp (2 * (k * LatinSeq.Counting.er n k)) - 1 := by
  classical
  set η := (k : ℝ) * LatinSeq.Counting.er n k with hη
  have η0 : 0 ≤ η := mul_nonneg (Nat.cast_nonneg _) (LatinSeq.Counting.er_nonneg _ _)
  set P : ℝ := ∏ i : Fin k, Real.exp i / n.factorial with hP
  have P0 : 0 < P := prod_pos fun i _ => div_pos (Real.exp_pos _) (LatinSeq.Counting.factorial_pos' n)
  have prodP : ∀ x : ℝ, ∏ i : Fin k, Real.exp i / n.factorial * Real.exp x = P * Real.exp (k * x) := by
    intro x
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  set R := (univ : Finset (Fin k → Perm (Fin n))).filter LatinSeq.IsRectangle with hR
  have bounds : ∀ σ ∈ R, P * Real.exp (-η) ≤ LatinSeq.seqLaw n k σ ∧ LatinSeq.seqLaw n k σ ≤ P * Real.exp η := by
    intro σ hσ
    have rect := (mem_filter.1 hσ).2
    have part : LatinSeq.IsPartial σ := fun i j h => rect i j h
    have one : ∀ i : Fin k, Real.exp i / n.factorial * Real.exp (-LatinSeq.Counting.er n k) ≤ (LatinSeq.available σ i : ℝ)⁻¹ ∧
        (LatinSeq.available σ i : ℝ)⁻¹ ≤ Real.exp i / n.factorial * Real.exp (LatinSeq.Counting.er n k) := by
      intro i
      obtain ⟨l, u⟩ := LatinSeq.Counting.reg_avoid (n := n) (i := i) (K := k) i.isLt.le hK
        (LatinSeq.rem_mem_regs (LatinSeq.isPartial_pre part i))
      rw [LatinSeq.available_eq]
      have f0 := LatinSeq.Counting.factorial_pos' n
      have z0 := lt_of_lt_of_le (mul_pos (Real.exp_pos _) f0) l
      have inv : ∀ x : ℝ, (Real.exp (-(i : ℝ) + x) * n.factorial)⁻¹ = Real.exp i / n.factorial * Real.exp (-x) := by
        intro x
        rw [mul_inv, ← Real.exp_neg, neg_add, neg_neg, Real.exp_add]; ring
      constructor
      · rw [← inv]; exact inv_anti₀ z0 u
      · have := inv_anti₀ (mul_pos (Real.exp_pos _) f0) l
        rw [sub_eq_add_neg, inv, neg_neg] at this
        exact this
    have e : LatinSeq.seqLaw n k σ = ∏ i, (LatinSeq.available σ i : ℝ)⁻¹ := by
      unfold LatinSeq.seqLaw; rw [if_pos rect]
    rw [e, hη, ← mul_neg, ← prodP, ← prodP]
    exact ⟨Finset.prod_le_prod₀ (fun i _ => mul_nonneg (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
        (Real.exp_pos _).le) fun i _ => (one i).1,
      Finset.prod_le_prod₀ (fun i _ => inv_nonneg.2 (Nat.cast_nonneg _)) fun i _ => (one i).2⟩
  have total : ∑ σ ∈ R, LatinSeq.seqLaw n k σ = 1 := by
    rw [← LatinSeq.sum_seqLaw (n := n) (t := k) hk]
    refine sum_subset (subset_univ _) fun σ _ h => ?_
    unfold LatinSeq.seqLaw
    rw [if_neg]
    exact fun c => h (mem_filter.2 ⟨mem_univ _, c⟩)
  have card : numRectangles n k = R.card := by
    unfold numRectangles
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have Rne : R.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro c
    rw [c, sum_empty] at total
    exact zero_ne_one total
  set N : ℝ := (R.card : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast card_pos.2 Rne
  have low : N * (P * Real.exp (-η)) ≤ 1 := by
    rw [← total, hN, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ hσ => (bounds σ hσ).1
  have high : 1 ≤ N * (P * Real.exp η) := by
    rw [← total, hN, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ hσ => (bounds σ hσ).2
  have ee : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have e2 : Real.exp (2 * η) = Real.exp η * Real.exp η := by rw [two_mul, Real.exp_add]
  have PU : P ≤ Real.exp η / N := by
    rw [le_div_iff₀ N0]
    have := mul_le_mul_of_nonneg_right low (Real.exp_pos η).le
    have e : N * (P * Real.exp (-η)) * Real.exp η = P * N * (Real.exp (-η) * Real.exp η) := by ring
    rwa [e, ee, mul_one, one_mul] at this
  have PL : Real.exp (-η) / N ≤ P := by
    rw [div_le_iff₀ N0]
    have := mul_le_mul_of_nonneg_right high (Real.exp_pos (-η)).le
    have e : N * (P * Real.exp η) * Real.exp (-η) = P * N * (Real.exp (-η) * Real.exp η) := by ring
    rwa [e, ee, mul_one, one_mul] at this
  have each : ∀ σ ∈ R, |LatinSeq.seqLaw n k σ - N⁻¹| ≤ (Real.exp (2 * η) - 1) / N := by
    intro σ hσ
    obtain ⟨l, u⟩ := bounds σ hσ
    have u' : LatinSeq.seqLaw n k σ ≤ Real.exp (2 * η) / N := by
      refine u.trans ((mul_le_mul_of_nonneg_right PU (Real.exp_pos _).le).trans (le_of_eq ?_))
      rw [e2]; ring
    have l' : Real.exp (-η) * Real.exp (-η) / N ≤ LatinSeq.seqLaw n k σ := by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right PL (Real.exp_pos _).le).trans l)
      ring
    have amgm : 2 ≤ Real.exp (2 * η) + Real.exp (-η) * Real.exp (-η) := by
      have h1 : Real.exp (2 * η) * (Real.exp (-η) * Real.exp (-η)) = 1 := by
        rw [e2]
        linear_combination (Real.exp (-η) * Real.exp η + 1) * ee
      have h2 := Real.exp_pos (2 * η)
      have h3 := mul_pos (Real.exp_pos (-η)) (Real.exp_pos (-η))
      nlinarith only [h1, h2, h3, sq_nonneg (Real.exp (2 * η) - 1)]
    rw [inv_eq_one_div, abs_le]
    refine ⟨?_, ?_⟩
    · rw [neg_le_sub_iff_le_add]
      have h4 := div_le_div_of_nonneg_right (show 1 ≤ Real.exp (-η) * Real.exp (-η) + (Real.exp (2 * η) - 1) by
        linarith) N0.le
      rw [add_div] at h4
      linarith
    · rw [sub_div]; linarith
  have sumR : ∑ σ : Fin k → Perm (Fin n), |LatinSeq.seqLaw n k σ - rectangleLaw n k σ| =
      ∑ σ ∈ R, |LatinSeq.seqLaw n k σ - N⁻¹| := by
    symm
    rw [sum_congr rfl (g := fun σ => |LatinSeq.seqLaw n k σ - rectangleLaw n k σ|)]
    · refine sum_subset (subset_univ _) fun σ _ h => ?_
      have nr : ¬LatinSeq.IsRectangle σ := fun c => h (mem_filter.2 ⟨mem_univ _, c⟩)
      unfold LatinSeq.seqLaw rectangleLaw
      rw [if_neg nr, if_neg nr, sub_zero, abs_zero]
    · intro σ hσ
      unfold rectangleLaw
      rw [if_pos (mem_filter.1 hσ).2, card]
  have s : ∑ σ ∈ R, |LatinSeq.seqLaw n k σ - N⁻¹| ≤ Real.exp (2 * η) - 1 := by
    refine (sum_le_sum each).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, ← hN]
    field_simp
  have pos : 0 ≤ Real.exp (2 * η) - 1 := by
    have := Real.one_le_exp (show 0 ≤ 2 * η by linarith)
    linarith
  rw [sumR]
  linarith

theorem theoremRows : TheoremRows := by
  intro k hk
  have small : ∀ δ > (0 : ℝ), δ ≤ 1 → ∀ᶠ n : ℕ in atTop, (k n : ℝ) ^ 3 ≤ δ ^ 3 * n := by
    intro δ δ0 _
    filter_upwards [hk.eventually_le_const δ0, eventually_ge_atTop 1] with n h n1
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    have p0 : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos n0 _
    rw [div_le_iff₀ p0] at h
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h 3
    have c : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; norm_num
    rwa [mul_pow, c] at this
  have size : ∀ᶠ n : ℕ in atTop, 2 * k n ≤ n ∧ 8 * (k n + 1) ≤ n := by
    filter_upwards [small 1 one_pos le_rfl, eventually_ge_atTop 100] with n h n100
    rw [one_pow, one_mul] at h
    have h' : k n ^ 3 ≤ n := by exact_mod_cast h
    have q : 16 * k n ≤ n := by
      by_contra c
      push Not at c
      have h1 := Nat.pow_lt_pow_left c (show 3 ≠ 0 by norm_num)
      have h2 : n * (64 * 64) ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      have e1 : (16 * k n) ^ 3 = 4096 * k n ^ 3 := by ring
      have e2 : n ^ 3 = n * (n * n) := by ring
      omega
    omega
  have eta : Tendsto (fun n : ℕ => (k n : ℝ) * LatinSeq.Counting.er n (k n)) atTop (𝓝 0) := by
    have up : Tendsto (fun n : ℕ => 18 * ((k n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) atTop (𝓝 0) := by
      simpa using (hk.pow 3).const_mul 18
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (LatinSeq.Counting.er_nonneg _ _))
      ?_ up
    filter_upwards [eventually_ge_atTop 1] with n n1
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    have c : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul n0.le]; norm_num
    have le : (k n : ℝ) * (k n + 1) * k n ≤ 2 * (k n : ℝ) ^ 3 := by
      have : (k n : ℝ) ^ 2 ≤ (k n : ℝ) ^ 3 := by
        have q : k n ^ 2 ≤ k n ^ 3 := by
          rcases Nat.eq_zero_or_pos (k n) with z | z
          · simp [z]
          · exact Nat.pow_le_pow_right z (by norm_num)
        exact_mod_cast q
      have e : (k n : ℝ) * (k n + 1) * k n = (k n : ℝ) ^ 3 + (k n : ℝ) ^ 2 := by ring
      rw [e]; linarith
    rw [div_pow, c]
    unfold LatinSeq.Counting.er
    have e : (k n : ℝ) * (9 * ((k n : ℝ) * ((k n : ℝ) + 1)) / n) = 9 * ((k n : ℝ) * (k n + 1) * k n) / n := by ring
    have e' : 18 * ((k n : ℝ) ^ 3 / n) = 9 * (2 * (k n : ℝ) ^ 3) / n := by ring
    rw [e, e']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) n0.le
  have second : Tendsto (fun n : ℕ => Real.exp (2 * ((k n : ℝ) * LatinSeq.Counting.er n (k n))) - 1) atTop (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto _).comp (eta.const_mul 2)).sub_const 1
    simpa using this
  have first : Tendsto (fun n : ℕ => LatinSeq.tvDist n (k n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε ε0
    obtain ⟨n₁, h⟩ := LatinSeq.theoremTVLinear (1 / 2) (by norm_num) (ε / 2) (by positivity)
    obtain ⟨n₂, h'⟩ := eventually_atTop.1 size
    refine ⟨max n₁ n₂, fun n hn => ?_⟩
    have t := h n (le_of_max_le_left hn) (k n) (by
      have q : 2 * k n ≤ n := (h' n (le_of_max_le_right hn)).1
      have : (2 * k n : ℝ) ≤ n := by exact_mod_cast q
      linarith)
    have t0 : 0 ≤ LatinSeq.tvDist n (k n) :=
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t0]
    linarith
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
    ?_ (by simpa using first.add second)
  filter_upwards [size] with n s
  have c := close_to_uniform (n := n) (k := k n) (by omega) s.2
  have tri : rowsDist n (k n) ≤ LatinSeq.tvDist n (k n) +
      (1 / 2) * ∑ σ : Fin (k n) → Perm (Fin n), |LatinSeq.seqLaw n (k n) σ - rectangleLaw n (k n) σ| := by
    unfold rowsDist LatinSeq.tvDist
    rw [← mul_add, ← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => abs_sub_le _ _ _) (by norm_num)
  linarith

end Intercalates.Extra
