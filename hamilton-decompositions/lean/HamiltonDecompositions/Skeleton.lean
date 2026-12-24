module

public import HamiltonDecompositions.Steps
public import TwoFactorizations.Skeleton

/-!
# The final argument: the main theorem from the steps

`mainTheorem_of_steps` is conditional: its hypotheses are the steps of `Steps.lean`.
-/

@[expose] public section

namespace HamiltonDecompositions

open Finset Filter
open OneFactorizations (regs Emu Ymat Word)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw pdens NormBound tendsto_bsize mul_bsize_le)
open scoped Classical Topology

noncomputable section

variable {N n k m L : ℕ}

/-! ## `H = o(1)` and `HD ∼ P_{2n}` -/

theorem col_equiv_product (hlow : LowerBound) (hgain : EntropyGain) (hcomp : Comparison)
    (hX : XwBound) :
    Tendsto Kn atTop (𝓝 0) ∧
      Tendsto (fun n => (numHamiltonDecompositions n : ℝ) / Pz (2 * n + 1) n) atTop (𝓝 1) := by
  obtain ⟨U, C, hU, hC0, hcomp⟩ := hcomp
  have hX' : ∀ w : Word, ∃ c : ℝ, Admissible w →
      ∀ᶠ n in atTop, avgF (2 * n + 1) n (Xw w) ≤ Kn n + c := by
    intro w
    by_cases hw : Admissible w
    · obtain ⟨c, hc⟩ := hX w hw; exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose c hc using hX'
  set R : ℕ → ℝ := fun n => (numHamiltonDecompositions n : ℝ) / Pz (2 * n + 1) n with hR
  have hRpos : ∀ n, 0 < R n := fun n =>
    div_pos (by exact_mod_cast numHamiltonDecompositions_pos n) (Pz_pos le_rfl)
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
      have hRn : Real.log (numHamiltonDecompositions n / Pz (2 * n + 1) n) = Real.log (R n) := rfl
      rw [hKn, hRn, hsum] at hid
      linarith
  refine ⟨hmain.1, ?_⟩
  have h := (Real.continuous_exp.tendsto 0).comp hmain.2
  rw [Real.exp_zero] at h
  exact h.congr fun n => Real.exp_log (hRpos n)

/-! ## The theorem -/

theorem mainTerm_pos {n : ℕ} (hn : 0 < n) : 0 < mainTerm n := by
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold mainTerm
  positivity

/-- **The main theorem from the steps.** Conditional: every hypothesis is a step of the first written proof. The six
hypotheses of the namespace `TwoFactorizations` do not depend on the class of the colours. -/
theorem mainTheorem_of_steps
    (sparse : TwoFactorizations.SparseCount) (gauss : TwoFactorizations.GaussIntegral)
    (inclusion : TwoFactorizations.InclusionExpansion) (normR : TwoFactorizations.NormTailRegular)
    (normC : TwoFactorizations.NormTailColours) (middle : TwoFactorizations.MiddleCount)
    (count : HamCount) (small : SmallDegrees) (lemmaH : LemmaH) (acyclic : AcyclicCells) (rowHam : RowHam)
    (zeroFree : ZeroFree) (taylor : TaylorForm)
    (stepDecoupling : StepDecoupling) (stepCross : StepCross) (stepSmallBlock : StepSmallBlock)
    (stepTwoBlocks : StepTwoBlocks) (stepGain : StepGain) (stepTemplates : StepTemplates)
    (stepConcentration : StepConcentration) (stepLower : StepLower) (stepComparison : StepComparison)
    (stepXw : StepXw) (stepDense : StepDense) (stepProduct : StepProduct) : MainTheorem := by
  have hdec : Decoupling := stepDecoupling lemmaH acyclic rowHam
  have hcross : CrossCollisions := stepCross lemmaH acyclic rowHam hdec
  have hsmall : SmallBlock := stepSmallBlock count small sparse gauss acyclic rowHam hdec hcross
  have hgain : EntropyGain := stepGain (stepTwoBlocks small hsmall)
  have templates : Templates := stepTemplates taylor
  have hconc : Concentration := stepConcentration inclusion normR zeroFree templates
  have hlow : LowerBound := stepLower small hsmall hconc
  have hcomp : Comparison := stepComparison inclusion normR normC zeroFree templates
  have hP : ProductAsymptotic := stepProduct count (stepDense inclusion normR zeroFree taylor) middle
  have h := (col_equiv_product hlow hgain hcomp stepXw).2.mul hP
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 : Pz (2 * n + 1) n ≠ 0 := (Pz_pos le_rfl).ne'
  have h2 := (mainTerm_pos hn).ne'
  field_simp

end

end HamiltonDecompositions
