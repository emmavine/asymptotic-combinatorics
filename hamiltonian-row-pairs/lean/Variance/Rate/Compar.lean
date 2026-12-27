module

public import Variance.Rate.Steps
public import LatinSeq.Comparison.Main

@[expose] public section

/-!
# `StepComparison`, with an error `C (1 + ∑ X_w) / b`

The proofs of `LatinSeq.Compare.taylorComparison` and `comparison_of_taylor` with their explicit errors.

Origin. The comparison of `log Z` for some rows of a Latin square and for a random regular graph, through cyclic words
in which every row is repeated, is that of Mira, preprint hexagon:2612.02237v1, Section 2.2 and Lemma 2.1.
-/

namespace Variance.Rate

open Finset Filter Equiv LatinSeq LatinSeq.Compare
open OneFactorizations.Sequential (Del Del_le_pow sum_inv_sq sum_log_le)
open scoped Classical Topology

noncomputable section

/-- The comparison of the two averages of the Taylor polynomial. -/
def TaylorRate : Prop :=
  ∀ L : ℕ, ∃ (U : Finset Word) (C : ℝ), (∀ W ∈ U, W.Admissible) ∧ 0 ≤ C ∧
    ∀ᶠ n in atTop, ∀ T ∈ facts n n,
      ∑ j ∈ Ioc (bsize n) n, (avgSub j T (Ptaylor L n j) - Emu n j (Ptaylor L n j)) ≤
        C / bsize n * (1 + ∑ W ∈ U, Xw W T)

theorem taylorRate (inc : InclusionExpansion) (tpl : LatinSeq.Templates) : TaylorRate := by
  intro L
  obtain ⟨K, v, w, H, hcyc, hF, C0, hC⟩ := tpl L
  have γ : ∀ i, Cyc (H i) := fun i => by
    have h := hcyc i
    have hx := h.choose_spec
    have hx1 := hx.2.choose_spec
    have hx2 := hx1.choose_spec
    exact ⟨h.choose, hx.1, hx.2.choose, hx1.choose, fun t => (hx2 t).1, fun t => (hx2 t).2⟩
  have hpg := fun i => per_pattern (H i) (γ i) (hF i) inc (le_max_right C0 0)
  choose D hD0 hD using hpg
  set U : Finset Word := univ.biUnion fun i => Uw (H i) (γ i) with hU
  set C : ℝ := ∑ i, D i with hCdef
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => hD0 i
  refine ⟨U, C, ?_, hC0, ?_⟩
  · intro W hW
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hW
    exact (mem_filter.1 hi).2
  filter_upwards [hC, eventually_all.2 hD, tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with n hn hDn hb hn0
  intro T hT
  have hTp : IsPartial T := mem_facts.1 hT
  set b := bsize n with hbdef
  set X : ℝ := ∑ W ∈ U, Xw W T with hX
  have hX0 : 0 ≤ X := sum_nonneg fun W _ => Xw_nonneg _ _
  have hbd : b ≤ n := bsize_le hn0
  have hstep : ∀ j ∈ Ioc b n, avgSub j T (Ptaylor L n j) - Emu n j (Ptaylor L n j) ≤
      C * (((j : ℝ) ^ 2)⁻¹ * (1 + X)) := by
    intro j hj
    rw [mem_Ioc] at hj
    obtain ⟨κ, c, hc, hP⟩ := hn j hj.1.le hj.2
    have hcard : (0 : ℝ) < (powersetCard j (univ : Finset (Fin n))).card := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact_mod_cast Nat.choose_pos hj.2
    have hR : (0 : ℝ) < (regs n j).card := by exact_mod_cast card_pos.2 (regs_nonempty hj.2)
    have h1 : avgSub j T (Ptaylor L n j) = κ + ∑ i, c i * avgSub j T (inj (H i)) := by
      have h : ∀ S ∈ powersetCard j (univ : Finset (Fin n)),
          Ptaylor L n j (colourGraphOn T S) = κ + ∑ i, c i * inj (H i) (colourGraphOn T S) := by
        intro S hS
        have hm := colourGraphOn_mem_regs hTp S
        rw [(mem_powersetCard.1 hS).2] at hm
        exact hP _ hm
      unfold avgSub
      rw [sum_congr rfl h, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hcard.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    have h2 : Emu n j (Ptaylor L n j) = κ + ∑ i, c i * Emu n j (inj (H i)) := by
      unfold Emu
      rw [sum_congr rfl hP, sum_add_distrib, sum_const, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hR.ne', sum_comm, sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, mul_div_assoc]
    rw [h1, h2, add_sub_add_left_eq_sub, ← sum_sub_distrib, hCdef, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hci : |c i| * (n : ℝ) ^ comps (H i) * (j : ℝ) ^ (H i).card ≤ max C0 0 * n :=
      (hc i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    have h3 := hDn i j hj.1.le hj.2 T hT (c i) hci
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) (by positivity)) (hD0 i))
    refine sum_le_sum_of_subset_of_nonneg ?_ fun W _ _ => Xw_nonneg _ _
    exact subset_biUnion_of_mem (fun i => Uw (H i) (γ i)) (mem_univ i)
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum, ← sum_mul]
  have h4 := sum_inv_sq (b := b) (d := n) (by omega) hbd
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 1 + X)) hC0
  refine h7.trans ?_
  exact le_of_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem comparison_of_taylorRate (nr : NormTailRegular) (nc : NormTailColours) (zf : ZeroFree)
    (tc : TaylorRate) : ComparisonRate := by
  obtain ⟨η, hη, L, CZ, hZF⟩ := zf
  have hZF := hZF L le_rfl
  obtain ⟨U, C, hU, hC0, htc⟩ := tc L
  obtain ⟨CP, hCP0, hPb⟩ := Ptaylor_bound L
  set K := 2 * L + 6 with hK
  obtain ⟨Cr, hr⟩ := nr 2 two_pos K
  obtain ⟨Cc, hc⟩ := nc 2 two_pos K
  set B : ℝ := 2 * max CZ 0 + max Cc 0 * (3 + CP) + 2 * max Cr 0 * CP + 2 * max Cr 0 with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ max Cc 0 * (3 + CP) := mul_nonneg (le_max_right _ _) (by linarith)
    have : 0 ≤ max Cr 0 * CP := mul_nonneg (le_max_right _ _) hCP0
    have : 0 ≤ max CZ 0 := le_max_right _ _
    have : 0 ≤ max Cr 0 := le_max_right _ _
    rw [hB]; linarith
  refine ⟨U, C + B, hU, add_nonneg hC0 hB0, ?_⟩
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall2 : Tendsto (fun n : ℕ => max Cr 0 * ((n : ℝ) ^ K)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (α := ℝ)
      (show K ≠ 0 by omega)).comp hN)).const_mul (max Cr 0)
    simpa using h
  filter_upwards [hZF, hr, hc, htc,
    hsmall2.eventually_le_const (show (0:ℝ) < 1 / 2 by norm_num),
    tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with n hzf hrn hcn htcn hsm2 hb hn0
  intro T hT
  have hTp : IsPartial T := mem_facts.1 hT
  set b := bsize n with hbdef
  set N : ℝ := (n : ℝ) with hNdef
  have hN1 : (1 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hn0
  have hN0 : (0 : ℝ) < N := by linarith
  set Mc : ℝ := (n.factorial : ℝ) with hMc
  have hMc1 : (1 : ℝ) ≤ Mc := by rw [hMc]; exact_mod_cast n.factorial_pos
  have hMcN : Real.log Mc ≤ N ^ 2 := by
    have h' : Mc ≤ N ^ n := by rw [hMc, hNdef]; exact_mod_cast Nat.factorial_le_pow n
    refine (Real.log_le_log (by linarith) h').trans ?_
    rw [Real.log_pow, ← hNdef, sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self hN0.le) hN0.le
  set tail : ℝ := (N ^ K)⁻¹ with htail
  have htail0 : 0 ≤ tail := by positivity
  set e4 : ℝ := (N ^ 4)⁻¹ with he4
  have he40 : 0 ≤ e4 := by positivity
  set Pm : ℝ := CP * N ^ (2 * L) with hPm
  have hPm0 : 0 ≤ Pm := by positivity
  -- one degree
  have hstep : ∀ j ∈ Ioc b n, avgSub j T (fun G => Real.log (Z G)) - Real.log (zbar n j) ≤
        (avgSub j T (Ptaylor L n j) - Emu n j (Ptaylor L n j)) + B * (N ^ 4)⁻¹ := by
    intro j hj
    rw [mem_Ioc] at hj
    have hj1 : 1 ≤ j := by omega
    set p := pdens n j with hp
    have hp0 : 0 < p := div_pos (by exact_mod_cast hj1) hN0
    have hp1 : p ≤ 1 := by
      rw [hp]; unfold pdens
      rw [div_le_one hN0, hNdef]
      exact_mod_cast hj.2
    have hpinv : p⁻¹ ≤ N := by
      rw [hp]; unfold pdens
      rw [inv_div, div_le_iff₀ (by exact_mod_cast hj1)]
      have h2 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ j by exact_mod_cast hj1) hN0.le
      linarith
    set base : ℝ := Real.log (Mc * p ^ n) with hbase
    have hbase' : |base| ≤ 2 * N ^ 2 := by
      have hlp : Real.log p ≤ 0 := Real.log_nonpos hp0.le hp1
      have hlp' : -N ≤ Real.log p := by
        have h := Real.log_le_self (inv_nonneg.2 hp0.le)
        rw [Real.log_inv] at h
        linarith
      have h1 := Real.log_nonneg hMc1
      have h2 : -(N ^ 2) ≤ N * Real.log p := by
        have h3 := mul_le_mul_of_nonneg_left hlp' hN0.le
        nlinarith
      have h5 : N * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN0.le hlp
      rw [hbase, Real.log_mul (by linarith) (pow_ne_zero _ hp0.ne'), Real.log_pow, ← hNdef, abs_le]
      constructor <;> linarith [sq_nonneg N]
    set W : Bip n → ℝ := fun G => (Wpoly G p).eval 1 with hW
    have hZW : ∀ G : Bip n, (Z G : ℝ) = Mc * p ^ n * W G := fun G => Wpoly_eval_one G hp0.ne'
    have hMp : 0 < Mc * p ^ n := mul_pos (by linarith) (pow_pos hp0 _)
    have hlog : ∀ G : Bip n, 0 < W G → Real.log (Z G) = base + Real.log (W G) := by
      intro G hG
      rw [hZW, Real.log_mul hMp.ne' hG.ne']
    -- good graphs
    have hgood : ∀ G ∈ regs n j, NormBound 2 n j G →
        0 < W G ∧ |Real.log (W G) - Ptaylor L n j G| ≤ max CZ 0 * e4 := by
      intro G hG hnb
      obtain ⟨hz, happ⟩ := hzf j hj.1.le hj.2 G hG hnb
      refine ⟨?_, happ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he40)⟩
      by_contra hneg
      push Not at hneg
      have h0 : W G = (Wpoly G p).eval 1 := rfl
      have h00 := (Wpoly_facts hj1 hj.2 G).1
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
        (Wpoly G p).continuous.continuousOn
        (show (0:ℝ) ∈ Set.Icc ((Wpoly G p).eval 1) ((Wpoly G p).eval 0) by
          rw [← h0, h00]; exact ⟨hneg, zero_le_one⟩)
      refine hz (t : ℂ) ?_ ?_
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ht.2.trans (Real.one_le_rpow (by exact_mod_cast hj1) hη.le)
      · rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, ← hp,
          show (Wpoly G p).eval t = 0 from ht0, map_zero]
    have hP : ∀ G : Bip n, |Ptaylor L n j G| ≤ Pm := fun G => hPb n j hj1 hj.2 G
    -- the side of the Latin square
    have hF : avgSub j T (fun G => Real.log (Z G)) ≤
        base + avgSub j T (Ptaylor L n j) + max CZ 0 * e4 + max Cc 0 * tail * (3 * N ^ 2 + Pm) := by
      set 𝒮 := powersetCard j (univ : Finset (Fin n)) with h𝒮
      have hcard : (0 : ℝ) < 𝒮.card := by
        rw [h𝒮, card_powersetCard, card_univ, Fintype.card_fin]
        exact_mod_cast Nat.choose_pos hj.2
      have hbad := hcn T hT j hj.1.le hj.2
      unfold avgSub at hbad ⊢
      rw [← h𝒮, div_le_iff₀ hcard] at hbad
      rw [← h𝒮, div_le_iff₀ hcard]
      have hpt : ∀ S ∈ 𝒮, Real.log (Z (colourGraphOn T S)) ≤
          (base + Ptaylor L n j (colourGraphOn T S) + max CZ 0 * e4) +
            (if NormBound 2 n j (colourGraphOn T S) then 0 else 1) * (3 * N ^ 2 + Pm) := by
        intro S hS
        have hSj := (mem_powersetCard.1 hS).2
        have hreg := colourGraphOn_mem_regs hTp S
        rw [hSj] at hreg
        set G := colourGraphOn T S with hG
        split
        · rename_i hnb
          obtain ⟨hpos, happ⟩ := hgood G hreg hnb
          rw [hlog G hpos, zero_mul, add_zero]
          have := (abs_le.1 happ).2
          linarith
        · have hZpos : 0 < Z G := Z_colourGraphOn_pos T (card_pos.1 (by omega))
          have hZle : (Z G : ℝ) ≤ Mc := by
            have h : Z G ≤ n.factorial := by
              refine (card_filter_le _ _).trans_eq ?_
              rw [card_univ, Fintype.card_perm, Fintype.card_fin]
            rw [hMc]; exact_mod_cast h
          have h1 : Real.log (Z G) ≤ N ^ 2 :=
            (Real.log_le_log (by exact_mod_cast hZpos) hZle).trans hMcN
          have h2 := (abs_le.1 hbase').1
          have h3 := (abs_le.1 (hP G)).1
          have h4 : 0 ≤ max CZ 0 * e4 := mul_nonneg (le_max_right _ _) he40
          rw [one_mul]
          linarith
      refine (sum_le_sum hpt).trans ?_
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, ← sum_mul]
      have h1 : 0 ≤ 3 * N ^ 2 + Pm := by positivity
      have h2 := mul_le_mul_of_nonneg_right (hbad.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Cc 0) htail0) hcard.le)) h1
      have e : (base + (∑ S ∈ 𝒮, Ptaylor L n j (colourGraphOn T S)) / 𝒮.card + max CZ 0 * e4 +
            max Cc 0 * tail * (3 * N ^ 2 + Pm)) * 𝒮.card =
          𝒮.card * base + (∑ S ∈ 𝒮, Ptaylor L n j (colourGraphOn T S)) +
            𝒮.card * (max CZ 0 * e4) + max Cc 0 * tail * 𝒮.card * (3 * N ^ 2 + Pm) := by
        field_simp
      rw [e]
      linarith
    -- the side of the random regular graph
    have hmu : base + Emu n j (Ptaylor L n j) ≤ Real.log (zbar n j) + max CZ 0 * e4 + 2 * max Cr 0 * tail +
          2 * max Cr 0 * tail * Pm := by
      set ℛ := regs n j with hℛ
      have hR : (0 : ℝ) < ℛ.card := by exact_mod_cast card_pos.2 (regs_nonempty hj.2)
      set good := ℛ.filter fun G => NormBound 2 n j G with hgd
      set bad := ℛ.filter fun G => ¬ NormBound 2 n j G with hbd
      have hsplit : ∀ f : Bip n → ℝ, ∑ G ∈ good, f G + ∑ G ∈ bad, f G = ∑ G ∈ ℛ, f G :=
        fun f => sum_filter_add_sum_filter_not ℛ _ f
      have hcards : (good.card : ℝ) + bad.card = ℛ.card := by
        have := card_filter_add_card_filter_not (s := ℛ) (fun G => NormBound 2 n j G)
        exact_mod_cast this
      set β : ℝ := bad.card / ℛ.card with hβ
      have hβ0 : 0 ≤ β := by positivity
      have hβt : β ≤ max Cr 0 * tail := by
        have h := hrn j (by omega) hj.2
        unfold Emu at h
        rw [← hℛ] at h
        have e : ∑ G ∈ ℛ, (if NormBound 2 n j G then (0:ℝ) else 1) = bad.card := by
          rw [hbd, card_filter, Nat.cast_sum]
          refine sum_congr rfl fun G _ => ?_
          by_cases hh : NormBound 2 n j G <;> simp [hh]
        rw [e] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) htail0)
      have hβ2 : β ≤ 1 / 2 := hβt.trans hsm2
      have hg : (good.card : ℝ) = (1 - β) * ℛ.card := by
        rw [hβ, sub_mul, one_mul, div_mul_cancel₀ _ hR.ne']; linarith
      have hg0 : (0 : ℝ) < good.card := by
        rw [hg]; exact mul_pos (by linarith) hR
      have hposW : ∀ G ∈ good, 0 < W G := fun G hG =>
        (hgood G (mem_filter.1 hG).1 (mem_filter.1 hG).2).1
      set m : ℝ := (∑ G ∈ good, W G) / good.card with hm
      have hgne : good.Nonempty := card_pos.1 (by exact_mod_cast hg0)
      have hm0 : 0 < m := div_pos (sum_pos hposW hgne) hg0
      have hJ := sum_log_le good W hposW hm0 (by rw [hm, mul_div_cancel₀ _ hg0.ne'])
      -- `m` is at most `z_j / (n! p^n)` divided by the probability of the good event
      have hmz : m * (1 - β) * (Mc * p ^ n) ≤ zbar n j := by
        have h1 : ∑ G ∈ good, (Z G : ℝ) ≤ ∑ G ∈ ℛ, (Z G : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
        have h2 : ∑ G ∈ good, (Z G : ℝ) = Mc * p ^ n * (m * good.card) := by
          rw [hm, div_mul_cancel₀ _ hg0.ne', mul_sum]
          exact sum_congr rfl fun G _ => hZW G
        unfold zbar Emu
        rw [← hℛ, le_div_iff₀ hR]
        refine le_trans (le_of_eq ?_) h1
        rw [h2, hg]; ring
      have hlm : base + Real.log m ≤ Real.log (zbar n j) + 2 * β := by
        have h1β : 0 < 1 - β := by linarith
        have h := Real.log_le_log (mul_pos (mul_pos hm0 h1β) hMp) hmz
        rw [Real.log_mul (mul_pos hm0 h1β).ne' hMp.ne', Real.log_mul hm0.ne' h1β.ne'] at h
        have h2 := Real.one_sub_inv_le_log_of_pos h1β
        have h3 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
          rw [inv_le_iff_one_le_mul₀ h1β]
          nlinarith [mul_nonneg hβ0 (show 0 ≤ 1 - 2 * β by linarith)]
        linarith
      have hgoodP : (∑ G ∈ good, Ptaylor L n j G) / good.card ≤ Real.log m + max CZ 0 * e4 := by
        rw [div_le_iff₀ hg0]
        have h1 : ∑ G ∈ good, Ptaylor L n j G ≤ ∑ G ∈ good, (Real.log (W G) + max CZ 0 * e4) := by
          refine sum_le_sum fun G hG => ?_
          have := (abs_le.1 (hgood G (mem_filter.1 hG).1 (mem_filter.1 hG).2).2).1
          linarith
        rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h1
        nlinarith
      set A : ℝ := (∑ G ∈ good, Ptaylor L n j G) / good.card with hA
      have hAP : |A| ≤ Pm := by
        rw [hA, abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun G _ => hP G).trans_eq ?_)
        rw [sum_const, nsmul_eq_mul, mul_comm]
      have hbadP : ∑ G ∈ bad, Ptaylor L n j G ≤ bad.card * Pm := by
        refine (sum_le_sum fun G _ => (le_abs_self _).trans (hP G)).trans_eq ?_
        rw [sum_const, nsmul_eq_mul]
      have hEmu : Emu n j (Ptaylor L n j) ≤ A + 2 * β * Pm := by
        unfold Emu
        rw [← hℛ, div_le_iff₀ hR, ← hsplit]
        have h1 : ∑ G ∈ good, Ptaylor L n j G = A * good.card := by
          rw [hA, div_mul_cancel₀ _ hg0.ne']
        have h2 : (bad.card : ℝ) = β * ℛ.card := by rw [hβ, div_mul_cancel₀ _ hR.ne']
        have h3 := mul_le_mul_of_nonneg_left (show -A ≤ Pm by
          have := (abs_le.1 hAP).1; linarith) (mul_nonneg hβ0 hR.le)
        rw [h2] at hbadP
        rw [h1, hg]
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right hβt hPm0
      linarith
    have h64 : (N ^ 6)⁻¹ ≤ e4 := inv_anti₀ (pow_pos hN0 _) (pow_le_pow_right₀ hN1 (by omega))
    have htailP : tail * Pm ≤ CP * e4 := by
      have e : tail * N ^ (2 * L) = (N ^ 6)⁻¹ := by
        rw [htail, hK, pow_add, mul_inv, mul_comm ((N ^ (2 * L))⁻¹), mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hN0.ne'), mul_one]
      rw [hPm, mul_left_comm, e]
      exact mul_le_mul_of_nonneg_left h64 hCP0
    have htailN : tail * N ^ 2 ≤ e4 := by
      have h1 : tail ≤ (N ^ 6)⁻¹ := inv_anti₀ (pow_pos hN0 _) (pow_le_pow_right₀ hN1 (by omega))
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
      rw [he4, show N ^ 6 = N ^ 4 * N ^ 2 by rw [← pow_add], mul_inv, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hN0.ne'), mul_one]
    have htaile : tail ≤ e4 := inv_anti₀ (pow_pos hN0 _) (pow_le_pow_right₀ hN1 (by omega))
    have h1 := mul_le_mul_of_nonneg_left
      (show tail * (3 * N ^ 2 + Pm) ≤ (3 + CP) * e4 by nlinarith) (le_max_right Cc 0)
    have h2 := mul_le_mul_of_nonneg_left htaile (show 0 ≤ 2 * max Cr 0 by linarith [le_max_right Cr 0])
    have h3 := mul_le_mul_of_nonneg_left htailP (show 0 ≤ 2 * max Cr 0 by linarith [le_max_right Cr 0])
    have h4 : B * (N ^ 4)⁻¹ = max CZ 0 * e4 + max CZ 0 * e4 + max Cc 0 * ((3 + CP) * e4) +
        2 * max Cr 0 * e4 * CP + 2 * max Cr 0 * e4 := by
      rw [hB, ← he4]; ring
    have h5 : 0 ≤ 2 * max Cr 0 * e4 := mul_nonneg (by linarith [le_max_right Cr 0]) he40
    rw [h4]
    nlinarith
  -- sum over the degrees
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have h1 := htcn T hT
  have h2 : ((n - b : ℕ) : ℝ) * (B * (N ^ 4)⁻¹) ≤ B * N⁻¹ := by
    have h3 : ((n - b : ℕ) : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast Nat.sub_le _ _
    refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg hB0 (by positivity))).trans ?_
    have h4 : N * (N ^ 4)⁻¹ ≤ N⁻¹ := by
      have e : N * (N ^ 4)⁻¹ = (N ^ 3)⁻¹ := by
        rw [show N ^ 4 = N * N ^ 3 by ring, mul_inv, mul_inv_cancel_left₀ hN0.ne']
      rw [e]
      exact inv_anti₀ hN0 (le_self_pow₀ hN1 (by omega))
    have := mul_le_mul_of_nonneg_left h4 hB0
    linarith
  have hX0 : 0 ≤ ∑ W ∈ U, Xw W T := sum_nonneg fun W _ => Xw_nonneg _ _
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hbn : (b : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast bsize_le hn0
  have h6 : B * N⁻¹ ≤ B / b * (1 + ∑ W ∈ U, Xw W T) := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left (inv_anti₀ hb0 hbn) hB0).trans ?_
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have e : (C + B) / (b : ℝ) * (1 + ∑ W ∈ U, Xw W T) =
      C / b * (1 + ∑ W ∈ U, Xw W T) + B / b * (1 + ∑ W ∈ U, Xw W T) := by ring
  rw [e]
  linarith

theorem stepComparison : Rate.StepComparison := fun inc nr nc zf tpl =>
  comparison_of_taylorRate nr nc zf (taylorRate inc tpl)

end

end Variance.Rate
