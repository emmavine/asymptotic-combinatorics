module

public import HamBip.Ratio

/-!
# The final argument: the theorem from the steps

`mainTheorem_of_steps` is **conditional**: its hypotheses are the steps of `Steps.lean`. The proof uses the exact identities of
`Glue.lean` and `Ratio.lean`, and the theorem `LatinSeq.numLatin_div_Pz` on the number of Latin squares.
-/

@[expose] public section

namespace HamBip

open Finset Equiv Filter
open LatinSeq (Bip Pz numLatin Word bsize)
open scoped Classical Topology

noncomputable section

variable {n t k b L : ℕ}

theorem tendsto_bsize_real : Tendsto (fun n => (bsize n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp LatinSeq.tendsto_bsize

/-- `2 bh n + 2 ≤ n` for `n` large. -/
theorem eventually_bh : ∀ᶠ n in atTop, 2 * bh n + 2 ≤ n := by
  filter_upwards [LatinSeq.eventually_mul_bsize_le 2, eventually_ge_atTop 100, LatinSeq.eventually_mul_bsize_le 4] with n h1 h2 h3
  unfold bh; omega

theorem Pn_pos (n : ℕ) : 0 < Pn n := mul_pos (by positivity) (Ph_pos (by omega))

/-- The entropy identity, with the averages over the complete lists. -/
theorem identity_avg (h : t + 2 * L = n) (hL : k + b = L) (ne : (full n t L).Nonempty) :
    EntU n t L k + Real.log ((full n t L).card / ((n.factorial : ℝ) ^ t * Ph n L)) =
      EU L (fun w : Pre n t k => Real.log (gf n b (rm w))) +
      avgH n t L fun F => ∑ m ∈ Ioc b L, (avgSubH m F.2 (fun G => Real.log (HP G)) - Real.log (hbar n (2 * m))) := by
  rw [entropy_identity h hL ne]
  congr 1
  subst hL
  have hc : (0 : ℝ) < (full n t (k + b)).card := by exact_mod_cast ne.card_pos
  have hi : ∀ i : Fin k, EU (k + b) (fun w : Pre n t k => Real.log (HP (rm (cut w i)) / hbar n (2 * (k + b - i)))) =
      avgH n t (k + b) fun F => avgSubH (k + b - i) F.2 (fun G => Real.log (HP G)) - Real.log (hbar n (2 * (k + b - i))) := by
    intro i
    rw [EU_rm_eq h (fun G => Real.log (HP G / hbar n (2 * (k + b - i)))) i]
    unfold avgH
    congr 1
    refine sum_congr rfl fun F hF => ?_
    have hz : 0 < hbar n (2 * (k + b - i)) := hbar_pos (by have := i.isLt; omega) (by omega)
    have hZ : ∀ S ∈ powersetCard (k + b - i.val) (univ : Finset (Fin (k + b))),
        Real.log (HP (uni F.2 S) / hbar n (2 * (k + b - i))) = Real.log (HP (uni F.2 S)) - Real.log (hbar n (2 * (k + b - i))) := by
      intro S hS
      refine Real.log_div ?_ hz.ne'
      have : 0 < HP (uni F.2 S) := by
        refine HP_uni_pos (mem_full.1 hF).2.1 (card_pos.1 ?_)
        rw [(mem_powersetCard.1 hS).2]
        have := i.isLt; omega
      exact_mod_cast this.ne'
    have hcard : (powersetCard (k + b - i.val) (univ : Finset (Fin (k + b)))).card ≠ 0 := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact (Nat.choose_pos (Nat.sub_le _ _)).ne'
    unfold avgSubH
    dsimp only
    rw [sum_congr rfl hZ, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀]
    exact_mod_cast hcard
  rw [sum_congr rfl fun i _ => hi i]
  unfold avgH
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun F _ => ?_
  refine sum_bij (fun i _ => k + b - i.val) (fun i _ => ?_) (fun a _ a' _ e => ?_) (fun m hm => ?_) (fun i _ => rfl)
  · have := i.isLt
    exact mem_Ioc.2 ⟨by omega, by omega⟩
  · have := a.isLt; have := a'.isLt
    exact Fin.ext (by omega)
  · rw [mem_Ioc] at hm
    exact ⟨⟨k + b - m, by omega⟩, mem_univ _, by change k + b - (k + b - m) = m; omega⟩

/-! ## `Ent = o(1)` and `D ∼ P` -/

theorem product_of_results (hlow : LowerBoundH) (hgain : EntropyGainH) (hcomp : ComparisonH) (hX : XwBoundH) :
    Tendsto Hn atTop (𝓝 0) ∧ Tendsto (fun n => (Dn n : ℝ) / Pn n) atTop (𝓝 1) := by
  obtain ⟨U, C, hU, hC0, hcomp⟩ := hcomp
  have hX' : ∀ w : Word, ∃ c : ℝ, AdmW w → ∀ᶠ n in atTop, avgH n (n % 2) (n / 2) (fun F => XwH w F.2) ≤ Hn n + c := by
    intro w
    by_cases hw : AdmW w
    · obtain ⟨c, hc⟩ := hX w hw; exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose c hc using hX'
  set R : ℕ → ℝ := fun n => (Dn n : ℝ) / Pn n with hR
  have hRpos : ∀ᶠ n in atTop, 0 < R n := by
    filter_upwards [hlow (1 / 2) (by norm_num)] with n hn
    linarith [show 1 - 1 / 2 ≤ R n from hn]
  have hmain : Tendsto Hn atTop (𝓝 0) ∧ Tendsto (fun n => Real.log (R n)) atTop (𝓝 0) := by
    refine OneFactorizations.squeeze_K_L (b := fun n => (bsize n : ℝ)) (C := C) (m := U.card) (D := ∑ w ∈ U, c w) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n => EntU_nonneg (Nat.mod_add_div n 2) (Nat.sub_le _ _)
    · exact tendsto_bsize_real
    · intro ε hε
      have hmin : 0 < min (ε / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
      filter_upwards [hlow _ hmin, hRpos] with n hn hpos
      have h1 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      have h2 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hRn : 1 - min (ε / 2) (1 / 2) ≤ R n := hn
      have hl := Real.one_sub_inv_le_log_of_pos hpos
      have hinv : (R n)⁻¹ ≤ 1 + ε := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith
      linarith
    · intro ε hε
      have hall : ∀ᶠ n in atTop, ∀ w ∈ U, avgH n (n % 2) (n / 2) (fun F => XwH w F.2) ≤ Hn n + c w :=
        (eventually_all_finset U).2 fun w hw => hc w (hU w hw)
      filter_upwards [hgain ε hε, hcomp ε hε, hall, eventually_bh, hRpos] with n hg hcp hxw hb hpos
      have ne : (full n (n % 2) (n / 2)).Nonempty := by
        rw [← card_pos, Nat.pos_iff_ne_zero]
        intro h0
        have : R n = 0 := by simp only [hR, Dn, h0, Nat.cast_zero, zero_div]
        rw [this] at hpos; exact lt_irrefl _ hpos
      have hid := identity_avg (n := n) (t := n % 2) (L := n / 2) (k := n / 2 - bh n) (b := bh n) (Nat.mod_add_div n 2) (by omega) ne
      have hcard : (0 : ℝ) < (full n (n % 2) (n / 2)).card := by exact_mod_cast ne.card_pos
      have hcp' : (avgH n (n % 2) (n / 2) fun F => ∑ m ∈ Ioc (bh n) (n / 2), (avgSubH m F.2 (fun G => Real.log (HP G)) - Real.log (hbar n (2 * m)))) ≤
          ε + C / bsize n * ∑ w ∈ U, avgH n (n % 2) (n / 2) fun F => XwH w F.2 := by
        unfold avgH
        rw [div_le_iff₀ hcard]
        refine (sum_le_sum hcp).trans_eq ?_
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm, ← sum_div, add_mul, mul_assoc,
          div_mul_cancel₀ _ hcard.ne', mul_comm ε]
      have hXsum : ∑ w ∈ U, (avgH n (n % 2) (n / 2) fun F => XwH w F.2) ≤ U.card * Hn n + ∑ w ∈ U, c w := by
        rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
        exact sum_le_sum fun w hw => hxw w hw
      have hmul := mul_le_mul_of_nonneg_left hXsum (div_nonneg hC0 (Nat.cast_nonneg (bsize n)) : (0 : ℝ) ≤ C / bsize n)
      have hH : EntU n (n % 2) (n / 2) (n / 2 - bh n) = Hn n := rfl
      have hRn : Real.log ((full n (n % 2) (n / 2)).card / ((n.factorial : ℝ) ^ (n % 2) * Ph n (n / 2))) = Real.log (R n) := rfl
      rw [hH, hRn] at hid
      linarith
  refine ⟨hmain.1, ?_⟩
  have h := (Real.continuous_exp.tendsto 0).comp hmain.2
  rw [Real.exp_zero] at h
  refine h.congr' ?_
  filter_upwards [hRpos] with n hn
  exact Real.exp_log hn

/-! ## The theorem -/

/-- Theorem A from the product formula and the constant. -/
theorem pairs_of_product (hP : Tendsto (fun n => (Dn n : ℝ) / Pn n) atTop (𝓝 1)) (hR : RatioDense) : TheoremPairs := by
  have h := (hP.mul (tendsto_constant hR)).div LatinSeq.numLatin_div_Pz one_ne_zero
  rw [one_mul, div_one] at h
  rw [TheoremPairs]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 h ε hε
  refine ⟨max n₀ 2, fun n hn p hp => ?_⟩
  have h2 : 2 ≤ n := (le_max_right _ _).trans hn
  have := hn₀ n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq] at this
  refine le_trans (le_of_eq ?_) this.le
  rw [numHamPairs_eq hp std_injective, ← Dn_eq h2]
  congr 2
  have a1 := (Pn_pos n).ne'
  have a2 := (LatinSeq.Pz_pos (n := n) le_rfl).ne'
  have a3 : (numLatin n : ℝ) ≠ 0 := by exact_mod_cast (LatinSeq.numLatin_pos n).ne'
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have e : ((n : ℝ) / Real.exp 1) ^ (n / 2) = ((Real.exp 1 / n) ^ (n / 2))⁻¹ := by rw [← inv_pow, inv_div]
  have a4 : (Real.exp 1 / (n : ℝ)) ^ (n / 2) ≠ 0 := pow_ne_zero _ (div_ne_zero (Real.exp_pos 1).ne' n0)
  change _ = (Dn n : ℝ) / Pn n * (Pn n / Pz n n * ((n : ℝ) / Real.exp 1) ^ (n / 2)) / ((numLatin n : ℝ) / Pz n n)
  rw [e]
  field_simp

/-- What remains to be proved. -/
structure Results : Prop where
  hamCount : HamCount
  avoid : AvoidH
  containAll : ContainAll
  containDense : ContainDense
  forest : ForestCount
  integral : IntegralFormula
  twoCycles : StepTwoCycles
  edge : StepEdge
  onePair : OnePair
  balance : SignBalance
  decoupling : StepDecoupling
  cross : StepCross
  smallBlock : StepSmallBlockH
  zeroFree : StepZeroFreeH
  taylor : StepTaylorH
  templates : StepTemplatesH
  dense : StepDenseH
  concentration : StepConcentrationH
  ratio : StepRatio
  twoBlocks : StepTwoBlocksH
  gain : StepGainH
  lower : StepLowerH
  comparison : StepComparisonH
  xw : StepXwH

/-- **The main theorem from the steps. Conditional**: every field of `Results` is a step of the paper proof. -/
theorem mainTheorem_of_steps (r : Results) : MainTheorem := by
  have two : TwoCycles := r.twoCycles r.integral
  have edge : EdgeProb := r.edge two
  have dec : Decoupling := r.decoupling two edge r.onePair
  have cross : CrossCells := r.cross edge
  have small : SmallBlockH := r.smallBlock r.hamCount r.avoid r.balance r.onePair dec cross
  have zero : ZeroFreeH := r.zeroFree r.hamCount r.forest
  have tay : TaylorFormH := r.taylor r.hamCount r.forest
  have tem : TemplatesH := r.templates tay
  have dense : DenseMainH := r.dense r.hamCount zero tem
  have conc : ConcentrationH := r.concentration r.hamCount r.containDense zero tem dense
  have ratio : RatioDense := r.ratio r.hamCount zero tay dense
  have gain : EntropyGainH := r.gain (r.twoBlocks r.hamCount r.avoid small)
  have low : LowerBoundH := r.lower r.hamCount r.avoid small conc
  have comp : ComparisonH := r.comparison r.hamCount zero tem
  have xw : XwBoundH := r.xw r.hamCount r.avoid r.containAll
  have A : TheoremPairs := pairs_of_product (product_of_results low gain comp xw).2 ratio
  exact ⟨A, decomp_of_pairs A⟩

end

end HamBip
