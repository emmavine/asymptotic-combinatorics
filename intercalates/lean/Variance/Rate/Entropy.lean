module

public import Variance.Rate.Steps

@[expose] public section

/-!
# `StepEntropy`, the rate `n^(-1/800)`

The final argument of `LatinSeq/Steps.lean` (`tendsto_Kn_of_results`) with the explicit errors.
-/

namespace Variance.Rate

open Finset Filter Equiv LatinSeq
open LatinSeq.Counting (As As_pow As_nonneg tendsto_As)
open scoped Classical Topology

noncomputable section

/-- The inequality `K + log (L_n / P_n) ≤ K/2 + errors`. -/
theorem entropy_ineq {n : ℕ} (hn : 0 < n) {U : Finset Word} {C g : ℝ} (hC0 : 0 ≤ C) {c : Word → ℝ}
    (hg : Epre n (n - bsize n) (fun σ => Real.log (ff n (bsize n) (rem σ))) ≤ Kn n / 2 + g)
    (hcp0 : ∀ F ∈ facts n n, ∑ j ∈ Ioc (bsize n) n, (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar n j)) ≤
      C / bsize n * (1 + ∑ w ∈ U, Xw w F))
    (hxw : ∀ w ∈ U, avgF n n (Xw w) ≤ Kn n + c w) :
    Kn n + Real.log (numLatin n / Pz n n) ≤
      Kn n / 2 + g + (C / bsize n + C / bsize n * (U.card * Kn n + ∑ w ∈ U, c w)) := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = C / bsize n := ⟨_, rfl⟩
  have hcp : ∀ F ∈ facts n n, ∑ j ∈ Ioc (bsize n) n,
      (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar n j)) ≤ ε + C / bsize n * ∑ w ∈ U, Xw w F :=
    fun F hF => (hcp0 F hF).trans (le_of_eq (by rw [hε]; ring))
  have hbd := bsize_le hn
  set k := n - bsize n with hk
  set m := bsize n with hm
  have hkm : k + m = n := by omega
  have hid := entropy_identity (n := n) (k := k) (b := m) hkm
  -- the sum of the terms of degree `> b`
  have hi : ∀ i : Fin k, Epre n k (fun σ => Real.log (Z (rem (pre σ i)) / zbar n (n - i))) =
      avgF n n (fun F => avgSub (n - i) F (fun G => Real.log (Z G)) - Real.log (zbar n (n - i))) := by
    intro i
    have hz : 0 < zbar n (n - i) := zbar_pos (by have := i.isLt; omega) (by omega)
    have h0 := Epre_rem_eq (n := n) hkm (fun G => Real.log (Z G / zbar n (n - i))) i
    have cast : ∀ (L : ℕ) (_ : L = n) (g : ∀ L, (Fin L → Perm (Fin n)) → ℝ),
        avgF n L (g L) = avgF n n (g n) := by intro L hL g; subst hL; rfl
    rw [h0, cast (k + m) hkm (fun L F => avgSub (k + m - i) F fun G => Real.log (Z G / zbar n (n - i))), hkm]
    unfold avgF
    congr 1
    refine sum_congr rfl fun F hF => ?_
    have hZ : ∀ S ∈ powersetCard (n - i.val) (univ : Finset (Fin n)),
        Real.log (Z (colourGraphOn F S) / zbar n (n - i)) =
          Real.log (Z (colourGraphOn F S)) - Real.log (zbar n (n - i)) := by
      intro S hS
      refine Real.log_div ?_ hz.ne'
      have h0 : 0 < Z (colourGraphOn F S) := by
        refine Z_colourGraphOn_pos F (card_pos.1 ?_)
        rw [(mem_powersetCard.1 hS).2]
        have := i.isLt
        omega
      exact_mod_cast h0.ne'
    have hcard : (powersetCard (n - i.val) (univ : Finset (Fin n))).card ≠ 0 := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact (Nat.choose_pos (Nat.sub_le _ _)).ne'
    unfold avgSub
    dsimp only
    rw [sum_congr rfl hZ, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀]
    exact_mod_cast hcard
  have hsum : ∑ i : Fin k, Epre n k (fun σ => Real.log (Z (rem (pre σ i)) / zbar n (n - i))) =
      avgF n n (fun F => ∑ j ∈ Ioc m n,
        (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar n j))) := by
    rw [sum_congr rfl fun i _ => hi i]
    unfold avgF
    rw [← sum_div, sum_comm]
    congr 1
    refine sum_congr rfl fun F _ => ?_
    refine sum_bij (fun i _ => n - i.val) (fun i _ => ?_) (fun a _ b _ h => ?_) (fun j hj => ?_)
      (fun i _ => rfl)
    · have := i.isLt
      exact mem_Ioc.2 ⟨by omega, by omega⟩
    · have := a.isLt
      have := b.isLt
      exact Fin.ext (by omega)
    · rw [mem_Ioc] at hj
      exact ⟨⟨n - j, by omega⟩, mem_univ _, by change n - (n - j) = j; omega⟩
  have hcard : (0 : ℝ) < (facts n n).card := by exact_mod_cast card_facts_pos n
  have hcp' : avgF n n (fun F => ∑ j ∈ Ioc m n,
        (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar n j))) ≤
      ε + C / m * ∑ w ∈ U, avgF n n (Xw w) := by
    unfold avgF
    rw [div_le_iff₀ hcard]
    refine (sum_le_sum hcp).trans_eq ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm, ← sum_div, add_mul, mul_assoc,
      div_mul_cancel₀ _ hcard.ne', mul_comm ε]
  have hXsum : ∑ w ∈ U, avgF n n (Xw w) ≤ U.card * Kn n + ∑ w ∈ U, c w := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun w hw => hxw w hw
  have hmul := mul_le_mul_of_nonneg_left hXsum (div_nonneg hC0 (Nat.cast_nonneg m) : (0:ℝ) ≤ C / m)
  have hKn : Kent n k = Kn n := rfl
  rw [hKn, hsum] at hid
  linarith

theorem stepEntropy : StepEntropy := by
  rintro ⟨Cl, hlow⟩ ⟨Cg, hgain⟩ ⟨U, C, hU, hC0, hcomp⟩ hX
  have hX' : ∀ w : Word, ∃ c : ℝ, w.Admissible → ∀ᶠ n in atTop, avgF n n (Xw w) ≤ Kn n + c := by
    intro w
    by_cases hw : w.Admissible
    · obtain ⟨c, hc⟩ := hX w hw; exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose c hc using hX'
  have hall : ∀ᶠ n in atTop, ∀ w ∈ U, avgF n n (Xw w) ≤ Kn n + c w :=
    (eventually_all_finset U).2 fun w hw => hc w (hU w hw)
  set D : ℝ := |∑ w ∈ U, c w| with hD
  set Al : ℝ := max Cl 0 with hAl
  set M : ℝ := 4 * (|Cg| + 2 * (C * (1 + D)) + 2 * Al) with hM
  have Al0 : 0 ≤ Al := le_max_right _ _
  have hsmall : ∀ᶠ n in atTop, Al * As n ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
    have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp tendsto_As).const_mul Al
    rw [mul_zero] at h
    exact h.eventually_le_const (by norm_num)
  have hU4 : ∀ᶠ n in atTop, C / bsize n * U.card ≤ 1 / 4 := by
    have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_bsize).const_div_atTop (C * U.card)
    filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n hn
    refine le_trans (le_of_eq ?_) hn
    simp only [Function.comp]; ring
  obtain ⟨n₀, H⟩ := eventually_atTop.1 (hlow.and (hgain.and (hcomp.and (hall.and (hsmall.and (hU4.and
    ((tendsto_As.eventually_ge_atTop 2).and (eventually_gt_atTop 0))))))))
  refine ⟨1 / 800, by norm_num, M, n₀, fun n hn t ht => ?_⟩
  obtain ⟨hl, hg, hcp, hxw, hs, h4, ha, h0⟩ := H n hn
  have a0 : 0 < As n := by linarith
  set y : ℝ := As n ^ (-(1 / 4 : ℝ)) with hy
  have y0 : 0 < y := Real.rpow_pos_of_pos a0 _
  have yn : (n : ℝ) ^ (-(1 / 800) : ℝ) = y := by
    rw [hy, As, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have ay : (As n)⁻¹ ≤ y := by
    rw [hy, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have bn : bsize n ≤ n := bsize_le h0
  -- the relative entropy of the first `t` rows
  have mono : relEnt n t ≤ Kn n := by
    have h1 := relEnt_mono (n := n) (show t ≤ n - bsize n by change t + bsize n ≤ n at ht; omega) (Nat.sub_le _ _)
    rw [relEnt_eq (Nat.sub_le n (bsize n))] at h1
    exact h1
  have K0 : 0 ≤ Kn n := Kent_nonneg (Nat.sub_le _ _)
  -- the lower bound for the logarithm
  set R : ℝ := (numLatin n : ℝ) / Pz n n with hR
  have Rl : 1 - Al * y ≤ R := by
    refine le_trans ?_ hl
    have := mul_le_mul_of_nonneg_right (le_max_left Cl 0) y0.le
    linarith
  have Rpos : 0 < R := by linarith
  have logR : -(2 * (Al * y)) ≤ Real.log R := by
    have h1 := Real.one_sub_inv_le_log_of_pos Rpos
    have h2 : R⁻¹ ≤ 1 + 2 * (Al * y) := by
      rw [inv_le_iff_one_le_mul₀ Rpos]
      have z : 0 ≤ Al * y := by positivity
      nlinarith
    linarith
  have key := entropy_ineq h0 hC0 hg hcp hxw
  have b0 : (0 : ℝ) < bsize n := by exact_mod_cast bsize_pos h0
  have ib : C / bsize n ≤ 2 * C * y := by
    have h : (As n) < (bsize n : ℝ) + 1 := Nat.lt_floor_add_one (As n)
    have h1 : As n / 2 ≤ bsize n := by linarith
    have h2 : ((bsize n : ℝ))⁻¹ ≤ 2 * y := by
      refine (inv_anti₀ (by linarith) h1).trans ?_
      rw [inv_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ay (by norm_num)
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left h2 hC0).trans (le_of_eq (by ring))
  have ib0 : 0 ≤ C / bsize n := div_nonneg hC0 b0.le
  have g1 : Cg / As n ≤ |Cg| * y := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (le_abs_self _) ay (inv_nonneg.2 a0.le) (abs_nonneg _)
  have c1 : C / bsize n * (U.card * Kn n + ∑ w ∈ U, c w) ≤ Kn n / 4 + 2 * C * y * D := by
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have := mul_le_mul_of_nonneg_right h4 K0
      linarith
    · refine (mul_le_mul_of_nonneg_left (le_abs_self _) ib0).trans ?_
      exact mul_le_mul_of_nonneg_right ib (abs_nonneg _)
  have fin : Kn n ≤ M * y := by
    have e : M * y = 4 * (|Cg| * y + 2 * C * y + 2 * C * y * D + 2 * (Al * y)) := by rw [hM]; ring
    rw [e]
    linarith
  refine mono.trans (fin.trans (le_of_eq ?_))
  rw [yn]

end

end Variance.Rate
