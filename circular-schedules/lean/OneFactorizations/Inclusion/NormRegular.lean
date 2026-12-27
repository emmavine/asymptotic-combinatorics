module

public import OneFactorizations.Inclusion.Tail

@[expose] public section

/-!
# The norm bound in the dense range `j^5 ≥ N^4`
-/

namespace OneFactorizations.Inclusion

open Finset Filter
open scoped Classical Topology

noncomputable section

set_option maxHeartbeats 1000000 in
lemma normBound_of_nice {n j : ℕ} (hn : 0 < n) (hj : 8 ≤ j) (hjd : j ≤ dg n)
    (G : SimpleGraph (Fin (2 * n)))
    (h : Nice ((j : ℝ) / (((2 * n : ℕ) : ℝ) - 1)) ((j : ℝ) ^ (2 / 3 : ℝ) / 2) G.edgeFinset) :
    NormBound n j G := by
  unfold NormBound
  revert G
  set N := 2 * n with hN
  intro G h x
  set p : ℝ := (j : ℝ) / ((N : ℝ) - 1) with hp
  set t : ℝ := (j : ℝ) ^ (2 / 3 : ℝ) / 2 with ht
  have dgc : (dg n : ℝ) = (N : ℝ) - 1 := by
    have : dg n + 1 = N := by unfold dg; omega
    have : (dg n : ℝ) + 1 = N := by exact_mod_cast this
    linarith
  have pd : pdens n j = p := by rw [pdens, hp, dgc]
  have hj8 : (8 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hjN : (j : ℝ) + 1 ≤ N := by
    have : j + 1 ≤ N := by unfold dg at hjd; omega
    exact_mod_cast this
  have hd : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hp0 : 0 < p := div_pos hj0 hd
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hd]; linarith
  have hpN : (j : ℝ) ≤ p * N := by
    rw [hp, div_mul_eq_mul_div, le_div_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (by linarith) hj0.le
  set w : Fin N → ℝ := fun u => ∑ v, ((if s(u, v) ∈ G.edgeFinset then 1 else 0) - p) * x v
    with hw
  have nice : ∑ u, w u ^ 2 ≤ t ^ 2 * ∑ u, x u ^ 2 := h x
  set X := ∑ u, x u ^ 2 with hX
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have row : ∀ u, ∑ v, Ymat G (pdens n j) u v / (N : ℕ) * x v = (w u + p * x u) / (p * N) := by
    intro u
    have e : ∀ v, Ymat G (pdens n j) u v / (N : ℕ) * x v =
        (((if s(u, v) ∈ G.edgeFinset then 1 else 0) - p) * x v
          + if u = v then p * x v else 0) / (p * N) := by
      intro v
      have N0 : (N : ℝ) ≠ 0 := by
        have : (0 : ℝ) < N := by linarith
        positivity
      have p0 := hp0.ne'
      rw [pd]
      unfold Ymat
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      by_cases huv : u = v
      · subst huv
        rw [if_pos rfl, if_pos rfl, if_neg (G.loopless.irrefl u)]
        ring
      rw [if_neg huv, if_neg huv, add_zero]
      split_ifs <;> field_simp <;> ring
    rw [sum_congr rfl fun v _ => e v, ← sum_div, sum_add_distrib, sum_ite_eq,
      if_pos (mem_univ u)]
  have pN0 : 0 < p * N := lt_of_lt_of_le hj0 hpN
  rw [sum_congr rfl fun u _ => by rw [row u]]
  simp only [div_pow]
  rw [← sum_div, div_le_iff₀ (pow_pos pN0 2)]
  have s1 : ∑ u, (w u + p * x u) ^ 2 ≤ 2 * (t ^ 2 * X) + 2 * X := by
    have each : ∀ u ∈ univ, (w u + p * x u) ^ 2 ≤ 2 * w u ^ 2 + 2 * x u ^ 2 := by
      intro u _
      have h1 : (p * x u) ^ 2 ≤ x u ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hp0.le hp1)
      nlinarith [sq_nonneg (w u - p * x u)]
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith
  refine s1.trans ?_
  set y : ℝ := (j : ℝ) ^ (1 / 3 : ℝ) with hy
  have y0 : 0 < y := Real.rpow_pos_of_pos hj0 _
  have y3 : y ^ 3 = j := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le]
    norm_num
  have ty : t = y ^ 2 / 2 := by
    rw [ht, hy, ← Real.rpow_natCast ((j : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hj0.le]
    norm_num
  have neg : (j : ℝ) ^ (-(1 / 3 : ℝ)) = y⁻¹ := by rw [hy, Real.rpow_neg hj0.le]
  have y2 : 2 ≤ y := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) y0.le ?_
    rw [y3]; linarith
  have key : 2 * t ^ 2 + 2 ≤ (y⁻¹) ^ 2 * (j : ℝ) ^ 2 := by
    have e : (y⁻¹) ^ 2 * (j : ℝ) ^ 2 = y ^ 4 := by
      rw [← y3]; field_simp
    rw [e, ty]
    have := pow_le_pow_left₀ (by norm_num) y2 4
    nlinarith
  rw [neg]
  have h1 := mul_le_mul_of_nonneg_right key X0
  have h2 : (y⁻¹) ^ 2 * (j : ℝ) ^ 2 * X ≤ (y⁻¹) ^ 2 * X * (p * N) ^ 2 := by
    have := pow_le_pow_left₀ hj0.le hpN 2
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ (y⁻¹) ^ 2 * X by positivity)
    linarith
  linarith

end

end OneFactorizations.Inclusion
