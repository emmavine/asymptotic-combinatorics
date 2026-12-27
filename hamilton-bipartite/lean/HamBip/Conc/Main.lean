module

public import HamBip.Conc.Upper

/-!
# `ConcentrationH`
-/

@[expose] public section

namespace HamBip.Conc

open Finset Filter Equiv Polynomial LatinSeq.Moments LatinSeq.MeanUpper
open LatinSeq (Bip regs Emu bsize Pat inj comps pdens Ymat NormBound tendsto_bsize)
open LatinSeq.DenseCase
open scoped Classical Topology

noncomputable section

theorem concentration_of (zf : ZeroFreeH) (dm : DenseMainH) (mu : MeanUpperH)
    (tv : ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → j ≤ n →
      Emu n j (fun G => (TaylorH L n j G - Emu n j (TaylorH L n j)) ^ 2) ≤ C * ((j : ℝ)⁻¹) ^ 3)
    (nt : LatinSeq.NormTailRegular) : ConcentrationH := by
  obtain ⟨η, hη, L1, CZ, hZ⟩ := zf
  obtain ⟨L2, hD⟩ := dm
  obtain ⟨L3, hM⟩ := mu
  set L := max L1 (max L2 L3) with hL
  obtain ⟨Cd, hd⟩ := hD L ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨δ, hδ0, hδlim, hMn⟩ := hM L ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨CV, hCV0, hV⟩ := tv L
  obtain ⟨CT, hT⟩ := nt 2 two_pos 2
  set CZ' : ℝ := |CZ| with hCZ'
  set CT' : ℝ := |CT| with hCT'
  set Cd' : ℝ := |Cd| with hCd'
  set R : ℕ → ℝ := fun n =>
    2 * Real.sqrt Cd' * Real.sqrt ((n : ℝ)⁻¹) +
      4 * Real.sqrt CV * (Real.sqrt (((bsize n + 1 : ℕ) : ℝ) - 1))⁻¹ +
      2 * (∑ j ∈ (Icc (bsize n) n).filter (fun j => 4 * j < n), δ n j) +
      4 * (CZ' + CT') * (n : ℝ)⁻¹ with hR
  have hlimR : Tendsto R atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
      have := h1.sqrt
      rwa [Real.sqrt_zero] at this
    have h3 : Tendsto (fun n : ℕ => (Real.sqrt (((bsize n + 1 : ℕ) : ℝ) - 1))⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
      have e : (fun n : ℕ => ((bsize n + 1 : ℕ) : ℝ) - 1) = fun n => (bsize n : ℝ) := by
        funext n; push_cast; ring
      rw [e]
      exact tendsto_natCast_atTop_atTop.comp tendsto_bsize
    have := (((h2.const_mul (2 * Real.sqrt Cd')).add (h3.const_mul (4 * Real.sqrt CV))).add
      (hδlim.const_mul 2)).add (h1.const_mul (4 * (CZ' + CT')))
    simpa only [mul_zero, add_zero] using this
  refine squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun j _ =>
    Emu_nonneg fun _ _ => abs_nonneg _) ?_ hlimR
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  have hsmall : ∀ᶠ n : ℕ in atTop, CT' + 1 ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hZ L (le_max_left _ _), hd, hMn, hV, hT, hlim.eventually_ge_atTop 2, hsmall,
    tendsto_bsize.eventually_ge_atTop 2, eventually_ge_atTop 2] with n hZn hdn hMn hVn hTn h2 hbig hb2 h2n
  have h1n : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1n
  have hn0 : (0 : ℝ) < n := by linarith
  have hCZ0 : 0 ≤ CZ' := abs_nonneg _
  have hCT0 : 0 ≤ CT' := abs_nonneg _
  set d : ℕ → ℝ := fun j => if 4 * j < n then δ n j else 0 with hd'
  have hd0 : ∀ j, 0 ≤ d j := by
    intro j
    simp only [hd']
    split_ifs
    · exact hδ0 _ _
    · exact le_rfl
  have hterm : ∀ j ∈ Icc (bsize n + 1) n,
      (Emu n j fun G => |(HP G : ℝ) / hbar n j - 1|) ≤
        Real.sqrt Cd' * Real.sqrt (((n : ℝ)⁻¹) ^ 3) + 2 * Real.sqrt CV * Real.sqrt (((j : ℝ)⁻¹) ^ 3) +
          2 * d j + 2 * (CZ' + CT') * ((n : ℝ) ^ 2)⁻¹ := by
    intro j hj
    rw [mem_Icc] at hj
    have hjn : j ≤ n := hj.2
    have hb : bsize n ≤ j := by omega
    have hbs : bsize n < j := by omega
    have hj0n : 0 < j := by omega
    have hj2 : 2 ≤ j := by omega
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj0n
    have hA : 0 ≤ Real.sqrt Cd' * Real.sqrt (((n : ℝ)⁻¹) ^ 3) := by positivity
    have hB : 0 ≤ 2 * Real.sqrt CV * Real.sqrt (((j : ℝ)⁻¹) ^ 3) := by positivity
    have hC : 0 ≤ 2 * (CZ' + CT') * ((n : ℝ) ^ 2)⁻¹ := by positivity
    by_cases h4 : n ≤ 4 * j
    · have h5 := (hdn j h4 hjn).1
      have h6 : (Emu n j fun G => |(HP G : ℝ) / hbar n j - 1|) ≤
          Real.sqrt Cd' * Real.sqrt (((n : ℝ)⁻¹) ^ 3) := by
        refine (Emu_abs_le_sqrt hjn _).trans ?_
        rw [← Real.sqrt_mul (abs_nonneg _)]
        refine Real.sqrt_le_sqrt (h5.trans ?_)
        rw [inv_pow]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have h7 := hd0 j
      linarith
    · have h4' : 4 * j < n := not_le.1 h4
      set p := pdens n j with hp
      have hp0 : 0 < p := div_pos hj0 hn0
      set D : ℝ := n.factorial * (n - 1).factorial * p ^ (2 * n) with hD
      have hD0 : 0 < D := by
        have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
        have : (0 : ℝ) < (n - 1).factorial := by exact_mod_cast (n - 1).factorial_pos
        positivity
      set Λb := Emu n j (TaylorH L n j) with hΛb
      set Δ : Bip n → ℝ := fun G => TaylorH L n j G - Λb with hΔ
      set ε : ℝ := CZ' * ((n : ℝ) ^ 4)⁻¹ with hε
      have hε0 : 0 ≤ ε := by positivity
      have hR2 : (2 : ℝ) ≤ (j : ℝ) ^ η :=
        h2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hb) hη.le)
      have hbad : (Emu n j fun G => if NormBound 2 n j G then 0 else 1) ≤ CT' * ((n : ℝ) ^ 2)⁻¹ :=
        (hTn j (by omega) hjn).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      have hbad1 : (Emu n j fun G => if NormBound 2 n j G then 0 else 1) < 1 := by
        refine hbad.trans_lt ?_
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]
        have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 (by norm_num)
        linarith
      have hgood : ∀ G ∈ regs n j, NormBound 2 n j G →
          0 < (WH G p).eval 1 ∧ (HP G : ℝ) = D * (WH G p).eval 1 ∧
            |Real.log ((WH G p).eval 1) - TaylorH L n j G| ≤ ε := by
        intro G hG hNB
        obtain ⟨hz, ha⟩ := hZn j hb hjn G hG hNB
        obtain ⟨h5, -⟩ := WH_pos_log hj0n hjn G hR2 hz
        refine ⟨h5, ?_, ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))⟩
        rw [hp, WH_eval_one hj0n hjn, ← hp, ← hD]
        field_simp
      have hzpos : 0 < hbar n j := hbar_pos hj2 hjn
      have hα : Real.log (hbar n j) - (Real.log D + Λb) ≤ δ n j := by
        have := hMn j hbs h4'
        linarith
      set ζ : Bip n → ℝ := fun G => (HP G : ℝ) / hbar n j with hζ
      have hζ0 : ∀ G, 0 ≤ ζ G := fun G => div_nonneg (Nat.cast_nonneg _) hzpos.le
      have hmean : Emu n j (fun G => ζ G - 1) = 0 := by
        have e : ζ = fun G : Bip n => (hbar n j)⁻¹ * (HP G : ℝ) := by
          funext G; simp only [hζ]; ring
        rw [Emu_sub, Emu_const hjn, e, Emu_mul]
        change (hbar n j)⁻¹ * hbar n j - 1 = 0
        rw [inv_mul_cancel₀ hzpos.ne', sub_self]
      have hpoint : ∀ G ∈ regs n j, |ζ G - 1| ≤
          2 * ((|Δ G| + (δ n j + ε)) + (if NormBound 2 n j G then 0 else 1)) + (ζ G - 1) := by
        intro G hG
        have key : max (1 - ζ G) 0 ≤ (|Δ G| + (δ n j + ε)) + (if NormBound 2 n j G then 0 else 1) := by
          have h0 : 0 ≤ |Δ G| + (δ n j + ε) := by
            have := hδ0 n j
            positivity
          refine max_le ?_ (add_nonneg h0 (by split_ifs <;> norm_num))
          by_cases hNB : NormBound 2 n j G
          · rw [if_pos hNB, add_zero]
            obtain ⟨h5, h6, h7⟩ := hgood G hG hNB
            have hζpos : 0 < ζ G := by
              simp only [hζ, h6]
              exact div_pos (mul_pos hD0 h5) hzpos
            have h8 := Real.log_le_sub_one_of_pos hζpos
            have h9 : Real.log (ζ G) = Real.log D + Real.log ((WH G p).eval 1) - Real.log (hbar n j) := by
              simp only [hζ]
              rw [h6, Real.log_div (mul_pos hD0 h5).ne' hzpos.ne', Real.log_mul hD0.ne' h5.ne']
            have h10 := (abs_le.1 h7).1
            have h11 := neg_abs_le (Δ G)
            have h12 : Δ G = TaylorH L n j G - Λb := rfl
            linarith
          · rw [if_neg hNB]
            have := hζ0 G
            linarith
        have e : |ζ G - 1| = 2 * max (1 - ζ G) 0 + (ζ G - 1) := by
          rcases le_total (ζ G) 1 with h | h
          · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
        rw [e]
        linarith
      have hΔ1 : (Emu n j fun G => |Δ G|) ≤ Real.sqrt CV * Real.sqrt (((j : ℝ)⁻¹) ^ 3) := by
        refine (Emu_abs_le_sqrt hjn _).trans ?_
        rw [← Real.sqrt_mul hCV0]
        exact Real.sqrt_le_sqrt (hVn j hb hjn)
      have hav := Emu_le hpoint
      rw [Emu_add, Emu_mul, Emu_add, Emu_add, Emu_const hjn, hmean, add_zero] at hav
      have hε2 : ε ≤ CZ' * ((n : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 (by norm_num))) hCZ0
      have hdj : d j = δ n j := if_pos h4'
      rw [hdj]
      change (Emu n j fun G => |ζ G - 1|) ≤ _
      linarith
  refine (sum_le_sum hterm).trans ?_
  have hcard : ((Icc (bsize n + 1) n).card : ℝ) ≤ n := by
    have : (Icc (bsize n + 1) n).card ≤ n := by
      rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hsub : Icc (bsize n + 1) n ⊆ Icc (bsize n) n := Icc_subset_Icc (Nat.le_succ _) le_rfl
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← mul_sum, ← mul_sum]
  have h1 : ((Icc (bsize n + 1) n).card : ℝ) *
      (Real.sqrt Cd' * Real.sqrt (((n : ℝ)⁻¹) ^ 3)) ≤ 2 * Real.sqrt Cd' * Real.sqrt ((n : ℝ)⁻¹) := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    have e : (n : ℝ) * Real.sqrt (((n : ℝ)⁻¹) ^ 3) = Real.sqrt ((n : ℝ)⁻¹) := by
      have h3 : ((n : ℝ)⁻¹) ^ 3 = ((n : ℝ)⁻¹) ^ 2 * (n : ℝ)⁻¹ := by ring
      rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← mul_assoc,
        mul_inv_cancel₀ hn0.ne', one_mul]
    rw [mul_left_comm, e]
    have : 0 ≤ Real.sqrt Cd' * Real.sqrt ((n : ℝ)⁻¹) := by positivity
    linarith
  have h2 : 2 * Real.sqrt CV * ∑ j ∈ Icc (bsize n + 1) n, Real.sqrt (((j : ℝ)⁻¹) ^ 3) ≤
      4 * Real.sqrt CV * (Real.sqrt (((bsize n + 1 : ℕ) : ℝ) - 1))⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (sum_inv_sqrt_cube_le (by omega : 2 ≤ bsize n + 1) _)
      (by positivity)).trans_eq ?_
    ring
  have h3 : ∑ j ∈ Icc (bsize n + 1) n, d j ≤ ∑ j ∈ (Icc (bsize n) n).filter (fun j => 4 * j < n), δ n j := by
    rw [sum_filter]
    exact sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hd0 j
  have h4 : ((Icc (bsize n + 1) n).card : ℝ) * (2 * (CZ' + CT') * ((n : ℝ) ^ 2)⁻¹) ≤
      4 * (CZ' + CT') * (n : ℝ)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    have e : (n : ℝ) * (2 * (CZ' + CT') * ((n : ℝ) ^ 2)⁻¹) = 2 * (CZ' + CT') * (n : ℝ)⁻¹ := by
      field_simp
    rw [e]
    have : 0 ≤ (CZ' + CT') * (n : ℝ)⁻¹ := by positivity
    linarith
  rw [hR]
  simp only
  linarith

theorem stepConcentrationH : StepConcentrationH := fun _ cont zf tpl dm =>
  concentration_of zf dm (meanUpperH zf cont tpl dm) (taylorVarianceH countVariance tpl)
    (LatinSeq.Moments.stepNormRegular (LatinSeq.Moments.stepMoments LatinSeq.NormExp.normTailExp))

end

end HamBip.Conc
