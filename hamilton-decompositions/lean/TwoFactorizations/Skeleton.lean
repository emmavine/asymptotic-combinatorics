module

public import TwoFactorizations.Steps

/-!
# The final argument: the main theorem from the steps

`mainTheorem_of_steps` takes the steps of `Steps.lean` as arguments. Each of them is proved in another file, and
`Main.lean` applies `mainTheorem_of_steps` to these proofs.
-/

@[expose] public section

namespace TwoFactorizations

open Finset Filter
open OneFactorizations (regs Emu Ymat Word)
open scoped Classical Topology

noncomputable section

variable {N n k m L : ℕ}

/-! ## The block size -/

theorem tendsto_bsize : Tendsto bsize atTop atTop := by
  have h : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 200)).comp h)

/-- `K b ≤ n` for large `n`, for every fixed `K`: the ranges of `j` and `k` in the steps are not empty. -/
theorem mul_bsize_le (K : ℕ) : ∀ᶠ n in atTop, K * bsize n ≤ n := by
  have h1 : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have h2 : Tendsto (fun x : ℝ => x ^ (-(199 / 200 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 := (h2.comp h1).eventually_lt_const (show (0:ℝ) < 1 / (3 * (K + 1)) by positivity)
  filter_upwards [h3, eventually_ge_atTop 1] with n h hn
  set x : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hb : (bsize n : ℝ) ≤ x ^ (1 / 200 : ℝ) := Nat.floor_le (by positivity)
  have he : x ^ (1 / 200 : ℝ) = x * x ^ (-(199 / 200 : ℝ)) := by
    nth_rewrite 2 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]; norm_num
  have h' : x ^ (-(199 / 200 : ℝ)) < 1 / (3 * (K + 1)) := h
  have hx3 : x ≤ 3 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hx]; push_cast; linarith
  have h4 : (K : ℝ) * bsize n ≤ n := by
    calc (K : ℝ) * bsize n ≤ (K + 1) * (x * (1 / (3 * (K + 1)))) := by
          refine mul_le_mul (by linarith) (hb.trans ?_) (by positivity) (by positivity)
          rw [he]
          exact mul_le_mul_of_nonneg_left h'.le hx0.le
      _ = x / 3 := by field_simp
      _ ≤ n := by linarith
  exact_mod_cast h4

/-! ## `H = o(1)` and `Col₂ ∼ P_{2n}` -/

theorem col_equiv_product (hlow : LowerBound) (hgain : EntropyGain) (hcomp : Comparison)
    (hX : XwBound) :
    Tendsto Kn atTop (𝓝 0) ∧
      Tendsto (fun n => (numTwoFactorizations n : ℝ) / Pz (2 * n + 1) n) atTop (𝓝 1) := by
  obtain ⟨U, C, hU, hC0, hcomp⟩ := hcomp
  have hX' : ∀ w : Word, ∃ c : ℝ, Admissible w →
      ∀ᶠ n in atTop, avgF (2 * n + 1) n (Xw w) ≤ Kn n + c := by
    intro w
    by_cases hw : Admissible w
    · obtain ⟨c, hc⟩ := hX w hw; exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose c hc using hX'
  set R : ℕ → ℝ := fun n => (numTwoFactorizations n : ℝ) / Pz (2 * n + 1) n with hR
  have hRpos : ∀ n, 0 < R n := fun n =>
    div_pos (by exact_mod_cast numTwoFactorizations_pos n) (Pz_pos le_rfl)
  have hmain : Tendsto Kn atTop (𝓝 0) ∧ Tendsto (fun n => Real.log (R n)) atTop (𝓝 0) := by
    refine OneFactorizations.squeeze_K_L (b := fun n => (bsize n : ℝ)) (C := C) (m := U.card)
      (D := ∑ w ∈ U, c w) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n => Kent_nonneg (Nat.sub_le _ _)
    · exact tendsto_natCast_atTop_atTop.comp tendsto_bsize
    · intro ε hε
      have hmin : 0 < min (ε / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
      filter_upwards [hlow _ hmin] with n hn
      have hpos := hRpos n
      have h1 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      have h2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hRn : 1 - min (ε / 2) (1 / 2) ≤ R n := hn
      have hl := Real.one_sub_inv_le_log_of_pos hpos
      have hinv : (R n)⁻¹ ≤ 1 + ε := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith
      linarith
    · intro ε hε
      have hall : ∀ᶠ n in atTop, ∀ w ∈ U, avgF (2 * n + 1) n (Xw w) ≤ Kn n + c w :=
        (eventually_all_finset U).2 fun w hw => hc w (hU w hw)
      filter_upwards [hgain ε hε, hcomp ε hε, hall, mul_bsize_le 1] with n hg hcp hxw hbd
      rw [one_mul] at hbd
      set k := n - bsize n with hk
      set m := bsize n with hm
      have hkm : k + m = n := by omega
      have hid := entropy_identity (n := n) (k := k) (b := m) hkm
      have hne : (facts (2 * n + 1) (k + m)).Nonempty := by rw [hkm]; exact facts_nonempty n
      -- the sum of the terms with more than `b` colours
      have hsum : ∑ i : Fin k, Epre n k
            (fun σ => Real.log (Z (rem (pre σ i)) / zbar (2 * n + 1) (n - i))) =
          avgF (2 * n + 1) (k + m) (fun F => ∑ j ∈ Ioc m (k + m),
            (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar (2 * n + 1) j))) := by
        have hi : ∀ i : Fin k, Epre n k
              (fun σ => Real.log (Z (rem (pre σ i)) / zbar (2 * n + 1) (n - i))) =
            avgF (2 * n + 1) (k + m) (fun F => avgSub (k + m - i) F (fun G => Real.log (Z G)) -
              Real.log (zbar (2 * n + 1) (k + m - i))) := by
          intro i
          have hj : n - i.val = k + m - i.val := by omega
          rw [hj, Epre_rem_eq hkm
            (fun G => Real.log (Z G / zbar (2 * n + 1) (k + m - i))) i]
          unfold avgF
          congr 1
          refine sum_congr rfl fun F hF => ?_
          have hz : 0 < zbar (2 * n + 1) (k + m - i) :=
            zbar_pos (by have := i.isLt; omega) (by omega)
          have hZ : ∀ S ∈ powersetCard (k + m - i.val) (univ : Finset (Fin (k + m))),
              Real.log (Z (unionOn F S) / zbar (2 * n + 1) (k + m - i)) =
                Real.log (Z (unionOn F S)) - Real.log (zbar (2 * n + 1) (k + m - i)) := by
            intro S hS
            refine Real.log_div ?_ hz.ne'
            have h0 : 0 < Z (unionOn F S) := by
              refine Z_unionOn_pos (mem_facts.1 hF) (card_pos.1 ?_)
              rw [(mem_powersetCard.1 hS).2]
              have := i.isLt
              omega
            exact_mod_cast h0.ne'
          have hcard : (powersetCard (k + m - i.val) (univ : Finset (Fin (k + m)))).card ≠ 0 := by
            rw [card_powersetCard, card_univ, Fintype.card_fin]
            exact (Nat.choose_pos (Nat.sub_le _ _)).ne'
          unfold avgSub
          dsimp only
          rw [sum_congr rfl hZ, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
            mul_div_cancel_left₀]
          exact_mod_cast hcard
        rw [sum_congr rfl fun i _ => hi i]
        unfold avgF
        rw [← sum_div, sum_comm]
        congr 1
        refine sum_congr rfl fun F _ => ?_
        refine sum_bij (fun i _ => k + m - i.val) (fun i _ => ?_) (fun a _ b _ h => ?_)
          (fun j hj => ?_) (fun i _ => rfl)
        · have := i.isLt
          exact mem_Ioc.2 ⟨by omega, by omega⟩
        · have := a.isLt
          have := b.isLt
          exact Fin.ext (by omega)
        · rw [mem_Ioc] at hj
          exact ⟨⟨k + m - j, by omega⟩, mem_univ _, by change k + m - (k + m - j) = j; omega⟩
      have hcp' : avgF (2 * n + 1) (k + m) (fun F => ∑ j ∈ Ioc m (k + m),
            (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar (2 * n + 1) j))) ≤
          ε + C / m * ∑ w ∈ U, avgF (2 * n + 1) (k + m) (Xw w) := by
        have hcp2 : ∀ F ∈ facts (2 * n + 1) (k + m), ∑ j ∈ Ioc m (k + m),
            (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar (2 * n + 1) j)) ≤
              ε + C / m * ∑ w ∈ U, Xw w F := by
          have key : ∀ M, M = n → ∀ F ∈ facts (2 * n + 1) M, ∑ j ∈ Ioc m M,
              (avgSub j F (fun G => Real.log (Z G)) - Real.log (zbar (2 * n + 1) j)) ≤
                ε + C / m * ∑ w ∈ U, Xw w F := by
            intro M hM
            subst hM
            exact hcp
          exact key _ hkm
        have hcard : (0 : ℝ) < (facts (2 * n + 1) (k + m)).card := by exact_mod_cast hne.card_pos
        unfold avgF
        rw [div_le_iff₀ hcard]
        refine (sum_le_sum hcp2).trans_eq ?_
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm, ← sum_div,
          add_mul, mul_assoc, div_mul_cancel₀ _ hcard.ne', mul_comm ε]
      have hXsum : ∑ w ∈ U, avgF (2 * n + 1) (k + m) (Xw w) ≤ U.card * Kn n + ∑ w ∈ U, c w := by
        rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
        refine sum_le_sum fun w hw => ?_
        have h1 := hxw w hw
        have key : ∀ M, M = n → avgF (2 * n + 1) M (Xw w) ≤ Kn n + c w := by
          intro M hM; subst hM; exact h1
        exact key _ hkm
      have hmul := mul_le_mul_of_nonneg_left hXsum
        (div_nonneg hC0 (Nat.cast_nonneg m) : (0:ℝ) ≤ C / m)
      have hKn : Kent n k = Kn n := rfl
      have hRn : Real.log (numTwoFactorizations n / Pz (2 * n + 1) n) = Real.log (R n) := rfl
      rw [hKn, hRn, hsum] at hid
      linarith
  refine ⟨hmain.1, ?_⟩
  have h := (Real.continuous_exp.tendsto 0).comp hmain.2
  rw [Real.exp_zero] at h
  exact h.congr fun n => Real.exp_log (hRpos n)

/-! ## The two forms of the main term -/

theorem numTwoFactors_pos {n : ℕ} (hn : 0 < n) : 0 < numTwoFactors (2 * n + 1) := by
  rw [numTwoFactors_eq]
  exact card_pos.2 (by simpa using regs_nonempty (n := n) (j := 1) hn)

theorem mainTerm_pos {n : ℕ} (hn : 0 < n) : 0 < mainTerm n := by
  have h1 : (0 : ℝ) < numTwoFactors (2 * n + 1) := by exact_mod_cast numTwoFactors_pos hn
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold mainTerm
  positivity

theorem explicitTerm_pos {n : ℕ} (hn : 0 < n) : 0 < explicitTerm n := by
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.pi_pos
  unfold explicitTerm
  positivity

/-- The two forms of the main term are equivalent, by the asymptotic number of 2-factors. -/
theorem mainTerm_div_explicitTerm (h : TwoFactorCount) :
    Tendsto (fun n => mainTerm n / explicitTerm n) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := h
  have hN : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp; omega) tendsto_id
  -- `n * log (N₂(N) / (…)) → -5/16`
  set r : ℕ → ℝ := fun N => (numTwoFactors N : ℝ) /
    (((N - 1).factorial : ℝ) * √((N : ℝ) / Real.pi) * Real.exp (-(3 / 4))) with hr
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (5 / (8 * ((2 * n + 1 : ℕ) : ℝ)))) atTop (𝓝 (5 / 16)) := by
    have : Tendsto (fun n : ℕ => (5 : ℝ) / (8 * (2 + 1 / n))) atTop (𝓝 (5 / (8 * (2 + 0)))) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.add hinv).const_mul 8) (by norm_num)
    rw [show (5 : ℝ) / (8 * (2 + 0)) = 5 / 16 by norm_num] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (Real.log (r (2 * n + 1)) + 5 / (8 * ((2 * n + 1 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => C * (1 / n)) ?_ (by simpa using hinv.const_mul C)
    filter_upwards [hN.eventually hC, eventually_gt_atTop 0] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hC0 : 0 ≤ C := by
      by_contra hneg
      have : C / ((2 * n + 1 : ℕ) : ℝ) ^ 2 < 0 := div_neg_of_neg_of_pos (not_le.1 hneg) (by positivity)
      exact absurd (h.trans_lt this) (not_lt.2 (abs_nonneg _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn']
    calc (n : ℝ) * |Real.log (r (2 * n + 1)) + 5 / (8 * ((2 * n + 1 : ℕ) : ℝ))|
        ≤ n * (C / ((2 * n + 1 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h hn'.le
      _ ≤ n * (C / (n : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC0 (by positivity) ?_) hn'.le
          push_cast
          exact pow_le_pow_left₀ hn'.le (by linarith) 2
      _ = C * (1 / n) := by field_simp
  have h3 : Tendsto (fun n : ℕ => 5 / 16 + (n : ℝ) * Real.log (r (2 * n + 1))) atTop (𝓝 0) := by
    have := (h2.sub h1).const_add (5 / 16)
    rw [show (5 / 16 : ℝ) + (0 - 5 / 16) = 0 by ring] at this
    refine this.congr fun n => ?_
    ring
  have h4 := (Real.continuous_exp.tendsto 0).comp h3
  rw [Real.exp_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have hm : (0 : ℝ) < numTwoFactors (2 * n + 1) := by exact_mod_cast numTwoFactors_pos hn
  have hfac : (0 : ℝ) < ((2 * n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hrpos : 0 < r (2 * n + 1) := by rw [hr]; positivity
  have hs : (((2 * n + 1 : ℕ) : ℝ) / Real.pi) ^ ((n : ℝ) / 2) = √(((2 * n + 1 : ℕ) : ℝ) / Real.pi) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have he : Real.exp (-(3 * n / 4)) = Real.exp (-(3 / 4)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hex : Real.exp (5 / 16) * Real.exp (-(35 / 48)) = Real.exp (-(5 / 12)) := by
    rw [← Real.exp_add]; norm_num
  have hmr : (numTwoFactors (2 * n + 1) : ℝ) = r (2 * n + 1) *
      (((2 * n).factorial : ℝ) * √(((2 * n + 1 : ℕ) : ℝ) / Real.pi) * Real.exp (-(3 / 4))) := by
    rw [hr]
    simp only [Nat.add_sub_cancel]
    rw [div_mul_cancel₀]
    positivity
  have hsq : (0 : ℝ) < √(((2 * n + 1 : ℕ) : ℝ) / Real.pi) := Real.sqrt_pos.2 (by positivity)
  change Real.exp (5 / 16 + n * Real.log (r (2 * n + 1))) = _
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hrpos, eq_div_iff (explicitTerm_pos hn).ne']
  unfold mainTerm explicitTerm
  have hcast : (2 * (n : ℝ) + 1) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, hs, he, hmr, ← hex]
  generalize ((n.factorial : ℝ) / (n : ℝ) ^ n) ^ (2 * n + 1) = A
  simp only [mul_pow]
  ring

/-! ## The theorem -/

/-- **The main theorem from the steps**, which are the arguments. -/
theorem mainTheorem_of_steps
    (small : SmallDegrees) (sparse : SparseCount) (gauss : GaussIntegral)
    (inclusion : InclusionExpansion) (normR : NormTailRegular) (normC : NormTailColours)
    (zeroFree : ZeroFree) (templates : Templates) (middle : MiddleCount) (count : TwoFactorCount)
    (stepSmallBlock : StepSmallBlock) (stepTwoBlocks : StepTwoBlocks) (stepGain : StepGain)
    (stepConcentration : StepConcentration) (stepLower : StepLower)
    (stepComparison : StepComparison) (stepXw : StepXw) (stepDense : StepDense)
    (stepProduct : StepProduct) : MainTheorem := by
  have hsmall : SmallBlock := stepSmallBlock small sparse gauss
  have hgain : EntropyGain := stepGain (stepTwoBlocks small hsmall)
  have hconc : Concentration := stepConcentration inclusion normR zeroFree templates
  have hlow : LowerBound := stepLower small hsmall hconc
  have hcomp : Comparison := stepComparison inclusion normR normC zeroFree templates
  have hP : ProductAsymptotic := stepProduct (stepDense inclusion normR zeroFree templates) middle
  have h1 : Tendsto (fun n => (numTwoFactorizations n : ℝ) / mainTerm n) atTop (𝓝 1) := by
    have h := (col_equiv_product hlow hgain hcomp stepXw).2.mul hP
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 : Pz (2 * n + 1) n ≠ 0 := (Pz_pos le_rfl).ne'
    have h2 := (mainTerm_pos hn).ne'
    field_simp
  refine ⟨h1, ?_⟩
  have h := h1.mul (mainTerm_div_explicitTerm count)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2 := (mainTerm_pos hn).ne'
  have h3 := (explicitTerm_pos hn).ne'
  field_simp

end

end TwoFactorizations
