module

public import HamiltonDecompositions.ComparisonTaylor
public import HamiltonDecompositions.Product
public import TwoFactorizations.ComparisonLog

/-!
# From the comparison of the Taylor polynomials to the comparison of the logarithms

Port of `Sequential/Analytic.lean` of the project `oneFactorizations`.
-/

@[expose] public section

namespace HamiltonDecompositions.Cmp

open Finset Filter Polynomial
open OneFactorizations (regs Emu Ymat Word)
open OneFactorizations.Sequential (log_deriv_bound abs_coeff_prod sum_log_le)
open TwoFactorizations (unionOn union rem pre avgSub bsize Admissible Xw mem_regs unionOn_adj union_adj rem_adj
  le_rem_iff unionOn_mem_regs union_mem_regs eq_top_of_mem_regs union_eq_top unionOn_comp rem_pre_eq le_unionOn
  pre_snoc_castSucc pre_snoc_last tendsto_bsize mul_bsize_le pdens NormBound edgePairs midDeg)
open scoped Classical Topology

noncomputable section

lemma normBound_two {n j : ℕ} {G : SimpleGraph (Fin (2 * n + 1))} (h : NormBound 1 n j G) : NormBound 2 n j G := by
  intro x
  refine (h x).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  have h0 : (0 : ℝ) ≤ (j : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma card_twoFactors_le (N : ℕ) : (hams N).card ≤ 2 ^ (N * N) := by
  have h : (univ : Finset (Fin N × Fin N → Bool)).card = 2 ^ (N * N) := by simp
  rw [← h]
  refine card_le_card_of_injOn (fun G p => decide (G.Adj p.1 p.2)) (fun _ _ => mem_univ _) fun G _ H _ hGH => ?_
  ext u v
  have := congrFun hGH (u, v)
  simpa using this

lemma Wpoly_facts {n j : ℕ} (hn : 0 < n) (hj : 1 ≤ j) (hjd : j ≤ n) (G : SimpleGraph (Fin (2 * n + 1))) :
    (Wpoly G (pdens n j)).eval 0 = 1 ∧
      ∀ k, |(Wpoly G (pdens n j)).coeff k| ≤ (((2 * n + 1 : ℕ) : ℝ) ^ 2) ^ k := by
  have hM : (0 : ℝ) < (hams (2 * n + 1)).card := card_twoFactors_pos hn
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hdr : (j : ℝ) ≤ n := by exact_mod_cast hjd
  have hd0 : (0 : ℝ) < n := by linarith
  have hdN : (n : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : n ≤ 2 * n + 1)
  have hp : 0 < pdens n j := div_pos (by linarith) hd0
  have hpinv : (pdens n j)⁻¹ ≤ N := by
    unfold pdens
    rw [inv_div, div_le_iff₀ (by linarith : (0:ℝ) < j)]
    have := mul_le_mul_of_nonneg_left hjr (show (0:ℝ) ≤ N by positivity)
    linarith
  have hN1 : 1 ≤ N := by linarith
  have hY : ∀ u w, |Ymat G (pdens n j) u w| ≤ N := by
    intro u w
    unfold OneFactorizations.Ymat
    have h0 : (0 : ℝ) ≤ (pdens n j)⁻¹ := inv_nonneg.2 hp.le
    split
    · rw [abs_zero]; linarith
    split
    · rw [abs_le]; constructor <;> linarith
    · rw [zero_sub, abs_neg, abs_one]; exact hN1
  refine ⟨?_, fun k => ?_⟩
  · unfold Wpoly
    rw [eval_mul, eval_C, eval_finsetSum]
    have : ∀ F ∈ hams (2 * n + 1), (∏ q ∈ edgePairs F,
        (1 + C (Ymat G (pdens n j) q.1 q.2) * X)).eval 0 = 1 := by
      intro F _
      rw [eval_prod]
      exact prod_eq_one fun v _ => by simp
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hM.ne']
  · unfold Wpoly
    rw [coeff_C_mul, finsetSum_coeff, abs_mul, abs_inv, Nat.abs_cast]
    have h : ∀ F ∈ hams (2 * n + 1), |(∏ q ∈ edgePairs F,
        (1 + C (Ymat G (pdens n j) q.1 q.2) * X)).coeff k| ≤ (N ^ 2) ^ k := by
      intro F hF
      refine (abs_coeff_prod _ _ (show 0 ≤ N by positivity) (fun q _ => hY _ _) k).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ k
      rw [sq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hc := card_edgePairs (hams_sub hF)
      rw [hN]
      exact_mod_cast (by omega : (edgePairs F).card ≤ 2 * n + 1)
    rw [inv_mul_le_iff₀ hM]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]

/-- The Taylor polynomial is polynomially bounded on every graph. -/
lemma Ptaylor_bound (L : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, 0 < n → 1 ≤ j → j ≤ n →
    ∀ G : SimpleGraph (Fin (2 * n + 1)), |Ptaylor L n j G| ≤ C * ((2 * n + 1 : ℕ) : ℝ) ^ (2 * L) := by
  obtain ⟨C0, hC1, hC⟩ := log_deriv_bound L
  refine ⟨L * C0, mul_nonneg (Nat.cast_nonneg _) (by linarith), ?_⟩
  intro n j hn hj hjd G
  obtain ⟨h0, hco⟩ := Wpoly_facts hn hj hjd G
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
  unfold Ptaylor
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ Icc 1 L, |iteratedDeriv i
      (fun t : ℝ => Real.log ((Wpoly G (pdens n j)).eval t)) 0 / i.factorial| ≤ C0 * N ^ (2 * L) := by
    intro i hi
    rw [mem_Icc] at hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have h := hC _ (N ^ 2) (one_le_pow₀ hN1) h0 hco k (by omega)
    rw [abs_div, Nat.abs_cast]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos _)).trans (h.trans ?_)
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by omega)) (by linarith)
  refine (sum_le_sum this).trans_eq ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show L + 1 - 1 = L by omega]
  ring

/-! ## Jensen on the good event, and the comparison -/

set_option maxHeartbeats 1000000 in
theorem comparison_of_taylor (nr : TwoFactorizations.NormTailRegular) (nc : TwoFactorizations.NormTailColours) (zf : ZeroFree)
    (tc : TaylorComparison) : Comparison := by
  obtain ⟨η, hη, L, CZ, hZF⟩ := zf
  obtain ⟨U, C, hU, hC0, htc⟩ := tc L
  obtain ⟨CP, hCP0, hPb⟩ := Ptaylor_bound L
  set K := 2 * L + 6 with hK
  obtain ⟨Cr, hr⟩ := nr K
  obtain ⟨Cc, hc⟩ := nc K
  refine ⟨U, C, hU, hC0, ?_⟩
  intro ε hε
  set B : ℝ := 2 * max CZ 0 + max Cc 0 * (3 + CP) + 2 * max Cr 0 * CP + 2 * max Cr 0 with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ max Cc 0 * (3 + CP) := mul_nonneg (le_max_right _ _) (by linarith)
    have : 0 ≤ max Cr 0 * CP := mul_nonneg (le_max_right _ _) hCP0
    have : 0 ≤ max CZ 0 := le_max_right _ _
    have : 0 ≤ max Cr 0 := le_max_right _ _
    rw [hB]; linarith
  have hN : Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  have hsmall : Tendsto (fun n : ℕ => B * (((2 * n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hN).const_mul B
  have hsmall2 : Tendsto (fun n : ℕ => max Cr 0 * (((2 * n + 1 : ℕ) : ℝ) ^ K)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (α := ℝ)
      (show K ≠ 0 by omega)).comp hN)).const_mul (max Cr 0)
    simpa using h
  filter_upwards [hZF, hr, hc, htc (ε / 2) (by positivity),
    hsmall.eventually_le_const (show (0:ℝ) < ε / 2 by positivity),
    hsmall2.eventually_le_const (show (0:ℝ) < 1 / 2 by norm_num),
    tendsto_bsize.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with n hzf hrn hcn htcn hsm hsm2 hb hn0
  intro T hT
  have hTp : IsPartial T := mem_facts.1 hT
  set b := bsize n with hbdef
  set N : ℝ := ((2 * n + 1 : ℕ) : ℝ) with hNdef
  have hN1 : (1 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
  have hN0 : (0 : ℝ) < N := by linarith
  set Mc : ℝ := ((hams (2 * n + 1)).card : ℝ) with hMc
  have hMc0 : 0 < Mc := card_twoFactors_pos hn0
  have hMc1 : (1 : ℝ) ≤ Mc := by
    have : 0 < (hams (2 * n + 1)).card := Nat.cast_pos.1 hMc0
    rw [hMc]; exact_mod_cast this
  have hMcN : Real.log Mc ≤ N ^ 2 := by
    have h' : Mc ≤ 2 ^ ((2 * n + 1) * (2 * n + 1)) := by rw [hMc]; exact_mod_cast card_twoFactors_le (2 * n + 1)
    refine (Real.log_le_log hMc0 h').trans ?_
    rw [Real.log_pow, Nat.cast_mul, ← hNdef, sq]
    have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    exact mul_le_of_le_one_right (by positivity) this
  set tail : ℝ := (N ^ K)⁻¹ with htail
  have htail0 : 0 ≤ tail := by positivity
  set e4 : ℝ := (N ^ 4)⁻¹ with he4
  have he40 : 0 ≤ e4 := by positivity
  set Pm : ℝ := CP * N ^ (2 * L) with hPm
  have hPm0 : 0 ≤ Pm := by positivity
  -- one degree
  have hstep : ∀ j ∈ Ioc b n,
      avgSub j T (fun G => Real.log (Z G)) - Real.log (zbar (2 * n + 1) j) ≤
        (avgSub j T (Ptaylor L n j) - Emu (2 * n + 1) (2 * j) (Ptaylor L n j)) + B * (N ^ 4)⁻¹ := by
    intro j hj
    rw [mem_Ioc] at hj
    have hj1 : 1 ≤ j := by omega
    set p := pdens n j with hp
    have hp0 : 0 < p := div_pos (by exact_mod_cast hj1) (by exact_mod_cast hn0)
    have hp1 : p ≤ 1 := by
      rw [hp]; unfold pdens
      rw [div_le_one (by exact_mod_cast hn0)]
      exact_mod_cast hj.2
    have hpinv : p⁻¹ ≤ N := by
      rw [hp]; unfold pdens
      rw [inv_div, div_le_iff₀ (by exact_mod_cast hj1)]
      have h1 : (n : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast (by omega : n ≤ 2 * n + 1)
      have h2 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ j by exact_mod_cast hj1) hN0.le
      linarith
    set base : ℝ := Real.log (Mc * p ^ (2 * n + 1)) with hbase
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
    set W : SimpleGraph (Fin (2 * n + 1)) → ℝ := fun G => (Wpoly G p).eval 1 with hW
    have hMp : 0 < Mc * p ^ (2 * n + 1) := mul_pos (by linarith) (pow_pos hp0 _)
    have hZW : ∀ G : SimpleGraph (Fin (2 * n + 1)), (Z G : ℝ) = Mc * p ^ (2 * n + 1) * W G := by
      intro G
      have h := Wpoly_eval_one G hp0.ne'
      simp only [hW]
      rw [h, ← hMc, mul_div_cancel₀ _ hMp.ne']
    have hlog : ∀ G : SimpleGraph (Fin (2 * n + 1)), 0 < W G → Real.log (Z G) = base + Real.log (W G) := by
      intro G hG
      rw [hZW, Real.log_mul hMp.ne' hG.ne']
    -- good graphs
    have hgood : ∀ G ∈ regs (2 * n + 1) (2 * j), NormBound 1 n j G →
        0 < W G ∧ |Real.log (W G) - Ptaylor L n j G| ≤ max CZ 0 * e4 := by
      intro G hG hnb
      obtain ⟨hz, happ⟩ := hzf j hj.1.le hj.2 G hG (normBound_two hnb)
      refine ⟨?_, happ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he40)⟩
      by_contra hneg
      push Not at hneg
      have h0 : W G = (Wpoly G p).eval 1 := rfl
      have h00 := (Wpoly_facts hn0 hj1 hj.2 G).1
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
        (Wpoly G p).continuous.continuousOn
        (show (0:ℝ) ∈ Set.Icc ((Wpoly G p).eval 1) ((Wpoly G p).eval 0) by
          rw [← h0, h00]; exact ⟨hneg, zero_le_one⟩)
      refine hz (t : ℂ) ?_ ?_
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ht.2.trans (Real.one_le_rpow (by exact_mod_cast hj1) hη.le)
      · rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, ← hp,
          show (Wpoly G p).eval t = 0 from ht0, map_zero]
    have hP : ∀ G : SimpleGraph (Fin (2 * n + 1)), |Ptaylor L n j G| ≤ Pm := fun G => hPb n j hn0 hj1 hj.2 G
    -- the side of the factorization
    have hF : avgSub j T (fun G => Real.log (Z G)) ≤
        base + avgSub j T (Ptaylor L n j) + max CZ 0 * e4 + max Cc 0 * tail * (3 * N ^ 2 + Pm) := by
      set 𝒮 := powersetCard j (univ : Finset (Fin n)) with h𝒮
      have hcard : (0 : ℝ) < 𝒮.card := by
        rw [h𝒮, card_powersetCard, card_univ, Fintype.card_fin]
        exact_mod_cast Nat.choose_pos hj.2
      have hbad := hcn T (facts_sub hT) j hj.1.le hj.2
      unfold avgSub at hbad ⊢
      rw [← h𝒮, div_le_iff₀ hcard] at hbad
      rw [← h𝒮, div_le_iff₀ hcard]
      have hpt : ∀ S ∈ 𝒮, Real.log (Z (unionOn T S)) ≤
          (base + Ptaylor L n j (unionOn T S) + max CZ 0 * e4) +
            (if NormBound 1 n j (unionOn T S) then 0 else 1) * (3 * N ^ 2 + Pm) := by
        intro S hS
        have hSj := (mem_powersetCard.1 hS).2
        have hreg : unionOn T S ∈ regs (2 * n + 1) (2 * j) := by
          have := unionOn_mem_regs hTp.two S
          rwa [hSj] at this
        set G := unionOn T S with hG
        split
        · rename_i hnb
          obtain ⟨hpos, happ⟩ := hgood G hreg hnb
          rw [hlog G hpos, zero_mul, add_zero]
          have := (abs_le.1 happ).2
          linarith
        · have hZpos : 0 < Z G := Z_unionOn_pos hTp (card_pos.1 (by omega))
          have hZle : (Z G : ℝ) ≤ Mc := by
            rw [hMc]; unfold Z; exact_mod_cast card_filter_le _ _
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
      have e : (base + (∑ S ∈ 𝒮, Ptaylor L n j (unionOn T S)) / 𝒮.card + max CZ 0 * e4 +
            max Cc 0 * tail * (3 * N ^ 2 + Pm)) * 𝒮.card
          = 𝒮.card * base + (∑ S ∈ 𝒮, Ptaylor L n j (unionOn T S))
            + 𝒮.card * (max CZ 0 * e4) + max Cc 0 * tail * 𝒮.card * (3 * N ^ 2 + Pm) := by
        field_simp
      rw [e]
      linarith
    -- the side of the random regular graph
    have hmu : base + Emu (2 * n + 1) (2 * j) (Ptaylor L n j) ≤
        Real.log (zbar (2 * n + 1) j) + max CZ 0 * e4 + 2 * max Cr 0 * tail +
          2 * max Cr 0 * tail * Pm := by
      set ℛ := regs (2 * n + 1) (2 * j) with hℛ
      have hR : (0 : ℝ) < ℛ.card := by exact_mod_cast card_pos.2 (regs_nonempty hj.2)
      set good := ℛ.filter fun G => NormBound 1 n j G with hgd
      set bad := ℛ.filter fun G => ¬ NormBound 1 n j G with hbd
      have hsplit : ∀ f : SimpleGraph (Fin (2 * n + 1)) → ℝ,
          ∑ G ∈ good, f G + ∑ G ∈ bad, f G = ∑ G ∈ ℛ, f G :=
        fun f => sum_filter_add_sum_filter_not ℛ _ f
      have hcards : (good.card : ℝ) + bad.card = ℛ.card := by
        have := card_filter_add_card_filter_not (s := ℛ) (fun G => NormBound 1 n j G)
        exact_mod_cast this
      set β : ℝ := bad.card / ℛ.card with hβ
      have hβ0 : 0 ≤ β := by positivity
      have hβt : β ≤ max Cr 0 * tail := by
        have h := hrn j (by omega) hj.2
        unfold Emu at h
        rw [← hℛ] at h
        have e : ∑ G ∈ ℛ, (if NormBound 1 n j G then (0:ℝ) else 1) = bad.card := by
          rw [hbd, card_filter, Nat.cast_sum]
          refine sum_congr rfl fun G _ => ?_
          by_cases hh : NormBound 1 n j G <;> simp [hh]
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
      -- `m` is at most `z_{2j} / (m₂ p^N)` divided by the probability of the good event
      have hmz : m * (1 - β) * (Mc * p ^ (2 * n + 1)) ≤ zbar (2 * n + 1) j := by
        have h1 : ∑ G ∈ good, (Z G : ℝ) ≤ ∑ G ∈ ℛ, (Z G : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
        have h2 : ∑ G ∈ good, (Z G : ℝ) = Mc * p ^ (2 * n + 1) * (m * good.card) := by
          rw [hm, div_mul_cancel₀ _ hg0.ne', mul_sum]
          exact sum_congr rfl fun G _ => hZW G
        unfold zbar Emu
        rw [← hℛ, le_div_iff₀ hR]
        refine le_trans (le_of_eq ?_) h1
        rw [h2, hg]; ring
      have hlm : base + Real.log m ≤ Real.log (zbar (2 * n + 1) j) + 2 * β := by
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
      have hEmu : Emu (2 * n + 1) (2 * j) (Ptaylor L n j) ≤ A + 2 * β * Pm := by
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
    have h4 : B * (N ^ 4)⁻¹ = max CZ 0 * e4 + max CZ 0 * e4 + max Cc 0 * ((3 + CP) * e4)
        + 2 * max Cr 0 * e4 * CP + 2 * max Cr 0 * e4 := by
      rw [hB, ← he4]; ring
    have h5 : 0 ≤ 2 * max Cr 0 * e4 := mul_nonneg (by linarith [le_max_right Cr 0]) he40
    rw [h4]
    nlinarith
  -- sum over the degrees
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have h1 := htcn T hT
  have h2 : ((n - b : ℕ) : ℝ) * (B * (N ^ 4)⁻¹) ≤ B * N⁻¹ := by
    have h3 : ((n - b : ℕ) : ℝ) ≤ N := by
      rw [hNdef]; exact_mod_cast (by omega : n - b ≤ 2 * n + 1)
    refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg hB0 (by positivity))).trans ?_
    have h4 : N * (N ^ 4)⁻¹ ≤ N⁻¹ := by
      have e : N * (N ^ 4)⁻¹ = (N ^ 3)⁻¹ := by
        rw [show N ^ 4 = N * N ^ 3 by ring, mul_inv, mul_inv_cancel_left₀ hN0.ne']
      rw [e]
      exact inv_anti₀ hN0 (le_self_pow₀ hN1 (by omega))
    have := mul_le_mul_of_nonneg_left h4 hB0
    linarith
  linarith

end

end HamiltonDecompositions.Cmp

namespace HamiltonDecompositions

/-- **The comparison of the logarithms**: the step `StepComparison`, proved. -/
theorem stepComparison : StepComparison := fun inc nr nc zf tpl =>
  Cmp.comparison_of_taylor nr nc zf (Cmp.taylorComparison inc tpl)

end HamiltonDecompositions
