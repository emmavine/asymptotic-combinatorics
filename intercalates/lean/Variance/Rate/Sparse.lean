module

public import Variance.Rate.Steps
public import LatinSeq.Sparse.Main

@[expose] public section

/-!
# `SparseRate`

The proof of `LatinSeq.Sparse.sparseUpper` with `T = ⌈a⌉ + 1` partial sums and `δ = 1 / a`, `a = n^(1/200)`.
-/

namespace Variance.Rate

open Finset Equiv Filter LatinSeq LatinSeq.Sparse
open OneFactorizations.SparseUpper (ratio_chain exp_partial)
open scoped Classical Topology

noncomputable section

theorem sparseRate : SparseRate := by
  refine ⟨4, ?_⟩
  filter_upwards [tendsto_Asc.eventually_ge_atTop 1000, eventually_ge_atTop 1] with n hbig hn1 k hk1 hk2
  change ((regs n k).card : ℝ) ≤ (1 + 4 / Asc n) * _
  set A := Asc n with hAdef
  have hA : 1 ≤ A := by linarith
  set δ : ℝ := 1 / A with hδ
  have δ0 : 0 < δ := by have : 0 < A := by linarith
                        positivity
  have δ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; exact hA
  have δh : 2 * δ ≤ 1 := by
    rw [hδ, mul_one_div, div_le_one (by linarith)]; linarith
  set T : ℕ := ⌈A⌉₊ + 1 with hTdef
  have TA : (T : ℝ) ≤ 3 * A := by
    have := Nat.ceil_lt_add_one (show 0 ≤ A by linarith)
    rw [hTdef]; push_cast; linarith
  set q : ℝ := (1 / 2) ^ T with hq
  have q0 : 0 ≤ q := by positivity
  have hT : q ≤ 1 - Real.exp (-δ) := by
    have two : 2 * A ≤ (2 : ℝ) ^ T := by
      have h1 : ((⌈A⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ⌈A⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self (n := ⌈A⌉₊)).le
      have h2 := Nat.le_ceil A
      rw [hTdef, pow_succ]; linarith
    have h3 : q ≤ δ / 2 := by
      rw [hq, one_div, inv_pow, hδ, div_div, one_div, mul_comm A]
      exact inv_anti₀ (by linarith) two
    have h4 : Real.exp (-δ) ≤ 1 - δ / 2 := by
      have h5 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -δ) (by rw [abs_neg, abs_of_pos δ0]; exact δ1))).2
      have h6 : (-δ) ^ 2 ≤ δ / 2 := by
        rw [neg_sq, sq]
        have := mul_le_mul_of_nonneg_left δh δ0.le
        linarith
      linarith
    linarith
  set K : ℝ := 228 + 8 * T with hK
  have K0 : 0 < K := by positivity
  have KA : K ≤ 252 * A := by rw [hK]; linarith
  have A0 : 0 < A := by linarith
  have kA : (k : ℝ) ≤ 2 * A := by
    have h1 : (bsize n : ℝ) ≤ A := Nat.floor_le A0.le
    have h2 : (k : ℝ) ≤ 2 * (bsize n : ℝ) := by exact_mod_cast hk2
    linarith
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set L : ℕ := 2 * k ^ 2 + T with hL
  have eL : (L : ℝ) = 2 * (k : ℝ) ^ 2 + T := by rw [hL]; push_cast; ring
  set ρ : ℝ := 8 * (L : ℝ) + 3 * (k : ℝ) ^ 2 with hρ
  set M : ℝ := ((n * k : ℕ) : ℝ) with hM
  have M0 : 0 < M := by rw [hM]; exact_mod_cast Nat.mul_pos hn1 hk1
  have NM : (n : ℝ) ≤ M := by rw [hM]; exact_mod_cast Nat.le_mul_of_pos_right n hk1
  have ρ0 : 0 ≤ ρ := by positivity
  have k2 : (k : ℝ) ^ 2 ≤ 4 * A ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ k) kA 2
    nlinarith
  have A2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have ρA : ρ ≤ K * A ^ 2 := by
    have h2 : 8 * (T : ℝ) ≤ 8 * T * A ^ 2 := le_mul_of_one_le_right (by positivity) A2
    rw [hρ, eL, hK]
    nlinarith
  have main : 2 * K * A ^ 4 / M ≤ min δ 1 := by
    have h1 : A ^ 200 ≤ M := by rw [Asc_pow n]; exact NM
    have h2 : (504 : ℝ) ≤ A ^ 194 := le_trans (by linarith) (le_self_pow₀ hA (by norm_num))
    have h3 : 504 * A ^ 6 ≤ M := by
      refine le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) ?_
      rw [← pow_add]; exact h1
    have h4 : 2 * K * A ^ 4 ≤ 504 * A ^ 5 := by
      have := mul_le_mul_of_nonneg_right KA (show 0 ≤ 2 * A ^ 4 by positivity)
      calc 2 * K * A ^ 4 = K * (2 * A ^ 4) := by ring
        _ ≤ 252 * A * (2 * A ^ 4) := this
        _ = 504 * A ^ 5 := by ring
    have h5 : 2 * K * A ^ 4 / M ≤ δ := by
      rw [hδ, div_le_div_iff₀ M0 A0, one_mul]
      refine le_trans (mul_le_mul_of_nonneg_right h4 A0.le) (le_trans (le_of_eq (by ring)) h3)
    exact le_min h5 (h5.trans δ1)
  set ε : ℝ := ρ / M with hε
  have ε0 : 0 ≤ ε := div_nonneg ρ0 M0.le
  have εle : 2 * A ^ 2 * ε ≤ min δ 1 := by
    refine le_trans ?_ main
    rw [hε, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ M0.le
    have := mul_le_mul_of_nonneg_left ρA (sq_nonneg A)
    nlinarith
  have ε1 : ε ≤ 1 := by
    have : ε ≤ 2 * A ^ 2 * ε := le_mul_of_one_le_left ε0 (by linarith)
    exact this.trans (εle.trans (min_le_right _ _))
  set Λ : ℝ := ((k : ℝ) - 1) ^ 2 / 2 with hΛ
  have Λ0 : 0 ≤ Λ := by positivity
  have Λk : 2 * Λ ≤ (k : ℝ) ^ 2 := by rw [hΛ]; nlinarith
  set a : ℝ := Λ * (1 - ε) with ha
  have a0 : 0 ≤ a := mul_nonneg Λ0 (by linarith)
  have aΛ : a ≤ Λ := mul_le_of_le_one_right Λ0 (by linarith)
  have aL : 2 * a + T ≤ L := by rw [eL]; nlinarith
  set c : ℝ := ((cls n k 0).card : ℝ) with hc
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have chain := ratio_chain (fun m => ((cls n k m).card : ℝ)) a a0 L fun m hm => by
    refine dbl_ratio hn1 hk1 (ρ := ρ) ?_
    have hm' : (m : ℝ) ≤ L := by exact_mod_cast hm.le
    rw [hρ]; push_cast; linarith
  have S : c * ∑ m ∈ range (L + 1), a ^ m / m.factorial ≤ ((n * k).factorial : ℝ) := by
    rw [mul_sum]
    refine (sum_le_sum fun m hm => chain m (by have := mem_range.1 hm; omega)).trans ?_
    exact_mod_cast sum_cls_le n k L
  have Ta := exp_partial a0 L T aL
  have q1 : Real.exp (-δ) ≤ 1 - q := by linarith
  have expo : Λ - δ ≤ a := by
    have e : a = Λ - Λ * ε := by rw [ha]; ring
    have h1 : Λ * ε ≤ 2 * A ^ 2 * ε := mul_le_mul_of_nonneg_right (by linarith) ε0
    have := h1.trans (εle.trans (min_le_left _ _))
    linarith
  have low : Real.exp (Λ - 2 * δ) ≤ ∑ m ∈ range (L + 1), a ^ m / m.factorial := by
    refine le_trans ?_ Ta
    have e : Real.exp (Λ - 2 * δ) = Real.exp (Λ - δ) * Real.exp (-δ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul (Real.exp_le_exp.2 expo) q1 (Real.exp_pos _).le (Real.exp_pos _).le
  have c1 : c * Real.exp (Λ - 2 * δ) ≤ ((n * k).factorial : ℝ) :=
    (mul_le_mul_of_nonneg_left low c0).trans S
  have c2 : c ≤ (1 + 4 / A) * ((n * k).factorial : ℝ) * Real.exp (-Λ) := by
    have e2 : Real.exp (2 * δ) ≤ 1 + 4 / A := by
      have t0 : 0 ≤ 2 * δ := by linarith
      have h := (abs_le.1 (Real.abs_exp_sub_one_le (x := 2 * δ) (by rw [abs_of_nonneg t0]; linarith))).2
      rw [abs_of_nonneg t0] at h
      have e : 4 / A = 2 * (2 * δ) := by rw [hδ]; ring
      rw [e]; linarith
    have e : Real.exp (2 * δ) * ((n * k).factorial : ℝ) * Real.exp (-Λ) =
        ((n * k).factorial : ℝ) / Real.exp (Λ - 2 * δ) := by
      rw [Real.exp_sub, Real.exp_neg]
      field_simp
    have h : c ≤ Real.exp (2 * δ) * ((n * k).factorial : ℝ) * Real.exp (-Λ) := by
      rw [e, le_div_iff₀ (Real.exp_pos _)]
      exact c1
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 (Nat.cast_nonneg _)) (Real.exp_pos _).le)
  have f0 : (0 : ℝ) < (k.factorial : ℝ) ^ (2 * n) := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  have r : ((regs n k).card : ℝ) * (k.factorial : ℝ) ^ (2 * n) ≤ c := by
    rw [hc]; exact_mod_cast regs_mul_le n k
  have := r.trans c2
  rw [← le_div_iff₀ f0] at this
  refine this.trans_eq ?_
  ring

end

end Variance.Rate
