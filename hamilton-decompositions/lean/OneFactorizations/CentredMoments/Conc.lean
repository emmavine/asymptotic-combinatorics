module

public import OneFactorizations.CentredMoments.Variance
public import OneFactorizations.Cumulants.Dense

@[expose] public section

/-!
# Concentration of the number of perfect matchings from an upper bound on its mean

`Concentration` follows from `NormTailRegular` and an upper bound on the mean of `Z` at the degrees `j < n`.
-/

namespace OneFactorizations.CentredMoments

open Finset Filter OneFactorizations.Inclusion OneFactorizations.Sequential
open scoped Classical Topology

noncomputable section

/-- An upper bound on `log z_j` for `b ≤ j < n`, with a summable error. -/
def MeanUpper (L : ℕ) : Prop :=
  ∃ δ : ℕ → ℕ → ℝ, (∀ n j, 0 ≤ δ n j) ∧
    Tendsto (fun n => ∑ j ∈ Ico (bsize n) n, δ n j) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j < n →
      Real.log (zbar (2 * n) j) ≤
        Real.log (((matchings (2 * n)).card : ℝ) * pdens n j ^ n) +
          Emu (2 * n) j (Ptaylor L n j) + δ n j

/-- `E |U - 1| = 2 E (1 - U)^+` when `E U = 1`. -/
lemma abs_dev_le {N j : ℕ} (hR : (regs N j).Nonempty) (U b : SimpleGraph (Fin N) → ℝ)
    (hU : Emu N j U = 1) (hb0 : ∀ G ∈ regs N j, 0 ≤ b G)
    (hb : ∀ G ∈ regs N j, 1 - U G ≤ b G) :
    Emu N j (fun G => |U G - 1|) ≤ 2 * Emu N j b := by
  have hc : (0 : ℝ) < (regs N j).card := by exact_mod_cast hR.card_pos
  unfold Emu at hU ⊢
  rw [div_eq_iff hc.ne', one_mul] at hU
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hc.le
  have z : ∑ G ∈ regs N j, (U G - 1) = 0 := by
    rw [sum_sub_distrib, hU, sum_const, nsmul_eq_mul, mul_one, sub_self]
  have pt : ∀ G ∈ regs N j, |U G - 1| ≤ (U G - 1) + 2 * b G := by
    intro G hG
    have h1 := hb G hG
    have h2 := hb0 G hG
    rw [abs_le]; constructor <;> linarith [le_abs_self (U G - 1)]
  refine (sum_le_sum pt).trans_eq ?_
  rw [sum_add_distrib, z, zero_add, mul_sum]

/-- `Concentration` from the norm tail and the upper bound on the mean. -/
theorem concentration_of_meanUpper (hN : NormTailRegular)
    (hM : ∃ L0 : ℕ, ∀ L ≥ L0, MeanUpper L) : Concentration := by
  obtain ⟨L0, hM⟩ := hM
  obtain ⟨η, hη, L1, CZ, hz⟩ :=
    Cumulants.zeroFreeAt_of_disc (zeroFreeDisc_of_rook ClusterExpansion.rookDisc)
  set L := max L0 L1 with hL
  obtain ⟨δ, hδ0, hδt, hδ⟩ := hM L (le_max_left _ _)
  have zf := hz L (le_max_right _ _)
  obtain ⟨Cd, hd⟩ :=
    Cumulants.dense_main_at Inclusion.inclusionExpansion Cumulants.templates η hη L CZ zf
  obtain ⟨Cv, hCv, hv⟩ := taylor_dispersion L
  obtain ⟨C1, h1⟩ := hN 2
  set CZ' : ℝ := max CZ 0 with hCZ'
  set Cd' : ℝ := max Cd 0 with hCd'
  set C1' : ℝ := max C1 0 with hC1'
  have hCZ0 : 0 ≤ CZ' := le_max_right _ _
  have hCd0 : 0 ≤ Cd' := le_max_right _ _
  have hC10 : 0 ≤ C1' := le_max_right _ _
  set h32 : ℕ → ℝ := fun j => ((j : ℝ) ^ (3 / 2 : ℝ))⁻¹ with h32def
  have h320 : ∀ j, 0 ≤ h32 j := fun j => by simp only [h32def]; positivity
  have hsum : Summable h32 := Real.summable_nat_rpow_inv.2 (by norm_num)
  have hNt : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by simp; omega) tendsto_id)
  set rest : ℕ → ℝ := fun n => CZ' * (((2 * n : ℕ) : ℝ) ^ 4)⁻¹ +
    Cd' * ((2 * n : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) + C1' * (((2 * n : ℕ) : ℝ) ^ 2)⁻¹ with hrest
  set bound : ℕ → ℝ := fun n => 2 * (Real.sqrt Cv * ∑' i, h32 (i + bsize n) +
    ((2 * n : ℕ) : ℝ) * rest n + ∑ j ∈ Ico (bsize n) n, δ n j) with hbound
  have hrt : Tendsto (fun n => ((2 * n : ℕ) : ℝ) * rest n) atTop (𝓝 0) := by
    have a : ∀ (c : ℝ) (r : ℝ), 0 < r →
        Tendsto (fun n : ℕ => c * ((2 * n : ℕ) : ℝ) ^ (-r)) atTop (𝓝 0) := fun c r hr => by
      simpa using ((tendsto_rpow_neg_atTop hr).comp hNt).const_mul c
    have t := ((a CZ' 3 (by norm_num)).add (a Cd' (1 / 2) (by norm_num))).add
      (a C1' 1 (by norm_num))
    simp only [add_zero] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have x0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    set x : ℝ := ((2 * n : ℕ) : ℝ) with hx
    have e1 : x * (x ^ 4)⁻¹ = x ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg x0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have e2 : x * x ^ (-(3 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
      nth_rewrite 1 [← Real.rpow_one x]
      rw [← Real.rpow_add x0]; norm_num
    have e3 : x * (x ^ 2)⁻¹ = x ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]; field_simp
    simp only [hrest, ← hx]
    rw [← e1, ← e2, ← e3]; ring
  have hbt : Tendsto bound atTop (𝓝 0) := by
    have t1 : Tendsto (fun n => Real.sqrt Cv * ∑' i, h32 (i + bsize n)) atTop (𝓝 0) := by
      simpa using ((tendsto_sum_nat_add h32).comp tendsto_bsize).const_mul (Real.sqrt Cv)
    simpa [hbound] using ((t1.add hrt).add hδt).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hbt
  · exact sum_nonneg fun j _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  filter_upwards [hv, hd, h1, zf, hδ, tendsto_bsize.eventually_ge_atTop 2,
    eventually_gt_atTop 0] with n hvn hdn h1n hzn hδn hb hn0
  set N : ℝ := ((2 * n : ℕ) : ℝ) with hNd
  have hN1 : (1 : ℝ) ≤ N := by rw [hNd]; exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hrest0 : 0 ≤ rest n := by
    simp only [hrest, ← hNd]
    have : (0 : ℝ) ≤ N := by linarith
    positivity
  have step : ∀ j ∈ Icc (bsize n) (dg n - bsize n),
      Emu (2 * n) j (fun G => |(Z G : ℝ) / zbar (2 * n) j - 1|) ≤
        2 * (Real.sqrt Cv * h32 j + rest n + if j < n then δ n j else 0) := by
    intro j hj
    rw [mem_Icc] at hj
    obtain ⟨hbj, hjd'⟩ := hj
    have hjd : j ≤ dg n := hjd'.trans (Nat.sub_le _ _)
    have hj1 : 1 ≤ j := by omega
    have hj2 : j + 2 ≤ 2 * n := by unfold dg at hjd'; omega
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hd0 : (0 : ℝ) < dg n := by
      have : 0 < dg n := by unfold dg; omega
      exact_mod_cast this
    set p := pdens n j with hp
    have hp0 : 0 < p := div_pos hj0 hd0
    have hzb : 0 < zbar (2 * n) j := zbar_pos hn0 hj1 hjd
    have hne : (regs (2 * n) j).Nonempty := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      unfold zbar Emu at hzb
      rw [h0] at hzb
      simp at hzb
    set R := regs (2 * n) j with hR
    have hRc : (0 : ℝ) < R.card := by exact_mod_cast hne.card_pos
    set Mc : ℝ := ((matchings (2 * n)).card : ℝ) with hMc
    have hM0 : (matchings (2 * n)).card ≠ 0 := (Entropy.card_matchings_pos hn0).ne'
    have hMcpos : (0 : ℝ) < Mc := by
      rw [hMc]; exact_mod_cast Entropy.card_matchings_pos hn0
    have hMp : 0 < Mc * p ^ n := mul_pos hMcpos (pow_pos hp0 _)
    set m := Emu (2 * n) j (Ptaylor L n j) with hm
    set ℓ := Real.log (zbar (2 * n) j) - (Real.log (Mc * p ^ n) + m) with hℓ
    set X : SimpleGraph (Fin (2 * n)) → ℝ := fun G => Ptaylor L n j G - m with hX
    set e4 : ℝ := (N ^ 4)⁻¹ with he4
    have he40 : 0 ≤ e4 := by positivity
    set bad : SimpleGraph (Fin (2 * n)) → ℝ := fun G => if NormBound n j G then 0 else 1 with hbad
    set U : SimpleGraph (Fin (2 * n)) → ℝ := fun G => (Z G : ℝ) / zbar (2 * n) j with hU
    have hU1 : Emu (2 * n) j U = 1 := by
      have : Emu (2 * n) j U = Emu (2 * n) j (fun G => (Z G : ℝ)) / zbar (2 * n) j := by
        unfold Emu
        simp only [hU]
        rw [← sum_div, div_right_comm]
      rw [this]
      exact div_self hzb.ne'
    have main : ∀ G ∈ R, 1 - U G ≤ |X G| + CZ' * e4 + max ℓ 0 + bad G := by
      intro G hG
      have nonneg : 0 ≤ |X G| + CZ' * e4 + max ℓ 0 :=
        add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hCZ0 he40)) (le_max_right _ _)
      have U0 : 0 ≤ U G := div_nonneg (Nat.cast_nonneg _) hzb.le
      by_cases hnb : NormBound n j G
      swap
      · simp only [hbad, if_neg hnb]; linarith
      simp only [hbad, if_pos hnb, add_zero]
      obtain ⟨hzf, happ⟩ := hzn j hbj hjd G hG hnb
      have hZW : (Z G : ℝ) = Mc * p ^ n * (Wpoly G p).eval 1 := Wpoly_eval_one G hp0.ne' hM0
      set W := (Wpoly G p).eval 1 with hW
      have W0 : 0 ≤ W := by
        have h : (0 : ℝ) ≤ Mc * p ^ n * W := hZW ▸ Nat.cast_nonneg _
        exact nonneg_of_mul_nonneg_right h hMp
      have Wne : W ≠ 0 := by
        intro h0
        refine hzf 1 ?_ ?_
        · rw [norm_one]
          exact Real.one_le_rpow (by exact_mod_cast hj1) hη.le
        · have : Polynomial.aeval (1 : ℂ) (Wpoly G p) = ((W : ℝ) : ℂ) := by
            rw [hW, ← Complex.coe_algebraMap, ← map_one (algebraMap ℝ ℂ),
              Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
          rw [this, h0, Complex.ofReal_zero]
      have Wpos : 0 < W := lt_of_le_of_ne W0 (Ne.symm Wne)
      have approx : |Real.log W - Ptaylor L n j G| ≤ CZ' * e4 :=
        happ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he40)
      have logU : Real.log (U G) = Real.log W - m - ℓ := by
        simp only [hU]
        rw [hZW, Real.log_div (mul_pos hMp Wpos).ne' hzb.ne', Real.log_mul hMp.ne' Wpos.ne', hℓ]
        ring
      have Upos : 0 < U G := by
        simp only [hU]
        rw [hZW]
        exact div_pos (mul_pos hMp Wpos) hzb
      have low : -(|X G| + CZ' * e4 + max ℓ 0) ≤ Real.log (U G) := by
        rw [logU]
        have a := (abs_le.1 approx).1
        have b := neg_abs_le (X G)
        have c := le_max_left ℓ 0
        simp only [hX] at b ⊢
        linarith
      have := Real.one_sub_inv_le_log_of_pos Upos
      have e := Real.add_one_le_exp (-(|X G| + CZ' * e4 + max ℓ 0))
      have f := (Real.le_log_iff_exp_le Upos).1 low
      linarith
    have dev := abs_dev_le hne U (fun G => |X G| + CZ' * e4 + max ℓ 0 + bad G) hU1
      (fun G _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hCZ0 he40))
        (le_max_right _ _)) (by simp only [hbad]; split <;> norm_num)) main
    refine dev.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have split : Emu (2 * n) j (fun G => |X G| + CZ' * e4 + max ℓ 0 + bad G) =
        Emu (2 * n) j (fun G => |X G|) + (CZ' * e4 + max ℓ 0) + Emu (2 * n) j bad := by
      unfold Emu
      rw [← hR, sum_add_distrib, sum_add_distrib, sum_add_distrib, add_div, add_div, add_div,
        sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel_left₀ _ hRc.ne',
        mul_div_cancel_left₀ _ hRc.ne', add_assoc (_ / _)]
    rw [split]
    -- the fluctuations of the Taylor polynomial
    have first : Emu (2 * n) j (fun G => |X G|) ≤ Real.sqrt Cv * h32 j := by
      have h := abs_avg_le R X
      unfold Emu
      rw [← hR]
      refine h.trans ?_
      have var : (∑ G ∈ R, X G ^ 2) / R.card ≤ Cv * (h32 j) ^ 2 := by
        obtain ⟨c, hc⟩ := hvn j hbj hjd hj2
        rw [← hR] at hc
        have mean : ∑ G ∈ R, X G ^ 2 ≤ ∑ G ∈ R, (Ptaylor L n j G - c) ^ 2 := by
          have z : ∑ G ∈ R, X G = 0 := by
            have : m * R.card = ∑ G ∈ R, Ptaylor L n j G := by
              rw [hm]; unfold Emu; rw [← hR, div_mul_cancel₀ _ hRc.ne']
            simp only [hX]
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← this]
            ring
          have e : ∀ G ∈ R, (Ptaylor L n j G - c) ^ 2 =
              X G ^ 2 + 2 * (m - c) * X G + (m - c) ^ 2 := fun G _ => by
            simp only [hX]; ring
          rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, z, mul_zero, add_zero]
          exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
        have e : (h32 j) ^ 2 = ((j : ℝ)⁻¹) ^ 3 := by
          simp only [h32def, inv_pow]
          rw [← Real.rpow_natCast ((j : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hj0.le,
            show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [e, div_le_iff₀ hRc]
        exact mean.trans hc
      refine (Real.sqrt_le_sqrt var).trans_eq ?_
      rw [Real.sqrt_mul hCv, Real.sqrt_sq (h320 j)]
    have badle : Emu (2 * n) j bad ≤ C1' * (N ^ 2)⁻¹ :=
      (h1n j hbj hjd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have lle : max ℓ 0 ≤ Cd' * N ^ (-(3 / 2 : ℝ)) + if j < n then δ n j else 0 := by
      have pos : 0 ≤ Cd' * N ^ (-(3 / 2 : ℝ)) :=
        mul_nonneg hCd0 (Real.rpow_nonneg (by linarith) _)
      split_ifs with hjn
      · refine max_le ?_ (add_nonneg pos (hδ0 _ _))
        have := hδn j hbj hjn
        rw [hℓ]; linarith
      · rw [add_zero]
        refine max_le ?_ pos
        have := (hdn j (not_lt.1 hjn) hjd).2
        exact (le_abs_self _).trans (this.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)))
    have e : rest n = CZ' * e4 + Cd' * N ^ (-(3 / 2 : ℝ)) + C1' * (N ^ 2)⁻¹ := by
      simp only [hrest, ← hNd, he4]
    rw [e]
    linarith
  refine (sum_le_sum step).trans ?_
  simp only [hbound]
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) zero_le_two
  · refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hsub : Icc (bsize n) (dg n - bsize n) ⊆
        (range (dg n + 1)).image (fun i => i + bsize n) := by
      intro j hj
      rw [mem_Icc] at hj
      exact mem_image.2 ⟨j - bsize n, mem_range.2 (by omega), by omega⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => h320 j).trans ?_
    rw [sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
    exact ((summable_nat_add_iff (bsize n)).2 hsum).sum_le_tsum _ fun i _ => h320 _
  · rw [sum_const, nsmul_eq_mul, ← hNd]
    refine mul_le_mul_of_nonneg_right ?_ hrest0
    have : (Icc (bsize n) (dg n - bsize n)).card ≤ 2 * n := by
      rw [Nat.card_Icc]; unfold dg; omega
    rw [hNd]; exact_mod_cast this
  · rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hδ0 _ _
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    exact mem_Ico.2 ⟨(mem_Icc.1 h1).1, h2⟩

end

end OneFactorizations.CentredMoments
