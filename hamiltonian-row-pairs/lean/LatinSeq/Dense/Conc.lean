module

public import LatinSeq.Dense.Main

@[expose] public section

/-!
# `StepConcentration`

The sparse degrees use `MeanUpper` (an upper bound for `log z_j`), so that only the positive part of `1 - Z/z_j`
has to be estimated.

Origin. That the mean deviation of `Z` has a small sum over the degrees is Proposition B.1 of Mira, preprint
hexagon:2612.02237v1; the proof is different.
-/

namespace LatinSeq.DenseCase

open Finset Filter Equiv Polynomial
open scoped Classical Topology

noncomputable section

lemma inv_sqrt_cube_le {j : ℕ} (hj : 2 ≤ j) :
    Real.sqrt (((j : ℝ)⁻¹) ^ 3) ≤
      2 * ((Real.sqrt ((j : ℝ) - 1))⁻¹ - (Real.sqrt j)⁻¹) := by
  have h2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  set a := Real.sqrt ((j : ℝ) - 1) with ha
  set b := Real.sqrt j with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = (j : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (j : ℝ) := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have e : Real.sqrt (((j : ℝ)⁻¹) ^ 3) = (b ^ 3)⁻¹ := by
    have : ((j : ℝ)⁻¹) ^ 3 = ((b ^ 3)⁻¹) ^ 2 := by
      rw [← hb2]; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have h1 : (b - a) * (b + a) = 1 := by linear_combination hb2 - ha2
  have e2 : a⁻¹ - b⁻¹ = (a * b * (a + b))⁻¹ := by
    have h3 : b - a = (b + a)⁻¹ := eq_inv_of_mul_eq_one_left h1
    rw [inv_sub_inv ha0.ne' hb0.ne', h3, add_comm b a, mul_inv (a * b), div_eq_mul_inv, mul_comm]
  rw [e, e2]
  have h4 : a * b * (a + b) ≤ 2 * b ^ 3 := by
    have := mul_le_mul (mul_le_mul_of_nonneg_right hab hb0.le) (add_le_add hab (le_refl b))
      (by positivity) (by positivity)
    refine this.trans_eq ?_
    ring
  have h5 := inv_anti₀ (by positivity) h4
  rw [mul_inv] at h5
  linarith

lemma sum_inv_sqrt_cube_le {m : ℕ} (hm : 2 ≤ m) (N : ℕ) :
    ∑ j ∈ Icc m N, Real.sqrt (((j : ℝ)⁻¹) ^ 3) ≤ 2 * (Real.sqrt ((m : ℝ) - 1))⁻¹ := by
  rcases lt_or_ge N m with h | h
  · rw [Icc_eq_empty (not_le.2 h), sum_empty]
    positivity
  have key : ∀ N, m ≤ N → ∑ j ∈ Icc m N, Real.sqrt (((j : ℝ)⁻¹) ^ 3) ≤
      2 * ((Real.sqrt ((m : ℝ) - 1))⁻¹ - (Real.sqrt N)⁻¹) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      rw [Icc_self, sum_singleton]
      exact inv_sqrt_cube_le hm
    | succ N hN ih =>
      rw [sum_Icc_succ_top (by omega)]
      have h1 := inv_sqrt_cube_le (j := N + 1) (by omega)
      have e : ((N + 1 : ℕ) : ℝ) - 1 = N := by push_cast; ring
      rw [e] at h1
      linarith
  have h1 := key N h
  have h2 : (0 : ℝ) ≤ (Real.sqrt N)⁻¹ := by positivity
  linarith

theorem stepConcentration : StepConcentration := by
  intro hNT hZF hTV hDM hMU
  obtain ⟨η, hη, L1, CZ, hZ⟩ := hZF
  obtain ⟨L2, hD⟩ := hDM
  obtain ⟨L3, hM⟩ := hMU
  set L := max L1 (max L2 L3) with hL
  obtain ⟨Cd, hd⟩ := hD L ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨δ, hδ0, hδlim, hMn⟩ := hM L ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨CV, hCV0, hV⟩ := hTV L
  obtain ⟨CT, hT⟩ := hNT 2 two_pos 2
  set CZ' : ℝ := |CZ| with hCZ'
  set CT' : ℝ := |CT| with hCT'
  set Cd' : ℝ := |Cd| with hCd'
  -- the majorant
  set R : ℕ → ℝ := fun n =>
    2 * Real.sqrt Cd' * Real.sqrt ((n : ℝ)⁻¹) +
      4 * Real.sqrt CV * (Real.sqrt ((bsize n : ℝ) - 1))⁻¹ +
      2 * (∑ j ∈ (Icc (bsize n) n).filter (fun j => 4 * j < n), δ n j) +
      4 * (CZ' + CT') * (n : ℝ)⁻¹ with hR
  have hlimR : Tendsto R atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
      have := h1.sqrt
      rwa [Real.sqrt_zero] at this
    have h3 : Tendsto (fun n : ℕ => (Real.sqrt ((bsize n : ℝ) - 1))⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
      exact tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
    have := (((h2.const_mul (2 * Real.sqrt Cd')).add (h3.const_mul (4 * Real.sqrt CV))).add
      (hδlim.const_mul 2)).add (h1.const_mul (4 * (CZ' + CT')))
    simpa only [mul_zero, add_zero] using this
  refine squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun j _ =>
    Emu_nonneg fun _ _ => abs_nonneg _) ?_ hlimR
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  have hsmall : ∀ᶠ n : ℕ in atTop, CT' + 1 ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hZ L (le_max_left _ _), hd, hMn, hV, hT, hlim.eventually_ge_atTop 2, hsmall,
    tendsto_bsize.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hZn hdn hMn hVn hTn h2 hbig hb2 h1n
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
  have hterm : ∀ j ∈ Icc (bsize n) (n - bsize n),
      (Emu n j fun G => |(Z G : ℝ) / zbar n j - 1|) ≤
        Real.sqrt Cd' * Real.sqrt (((n : ℝ)⁻¹) ^ 3) + 2 * Real.sqrt CV * Real.sqrt (((j : ℝ)⁻¹) ^ 3) +
          2 * d j + 2 * (CZ' + CT') * ((n : ℝ) ^ 2)⁻¹ := by
    intro j hj
    rw [mem_Icc] at hj
    have hjn : j ≤ n := by omega
    have hb : bsize n ≤ j := hj.1
    have hj0n : 0 < j := by omega
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj0n
    have hA : 0 ≤ Real.sqrt Cd' * Real.sqrt (((n : ℝ)⁻¹) ^ 3) := by positivity
    have hB : 0 ≤ 2 * Real.sqrt CV * Real.sqrt (((j : ℝ)⁻¹) ^ 3) := by positivity
    have hC : 0 ≤ 2 * (CZ' + CT') * ((n : ℝ) ^ 2)⁻¹ := by positivity
    by_cases h4 : n ≤ 4 * j
    · have h5 := (hdn j h4 hjn).1
      have h6 : (Emu n j fun G => |(Z G : ℝ) / zbar n j - 1|) ≤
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
      set D : ℝ := n.factorial * p ^ n with hD
      have hD0 : 0 < D := by
        have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
        positivity
      set Λb := Emu n j (Ptaylor L n j) with hΛb
      set Δ : Bip n → ℝ := fun G => Ptaylor L n j G - Λb with hΔ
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
          0 < (Wpoly G p).eval 1 ∧ (Z G : ℝ) = D * (Wpoly G p).eval 1 ∧
            |Real.log ((Wpoly G p).eval 1) - Ptaylor L n j G| ≤ ε := by
        intro G hG hNB
        obtain ⟨hz, ha⟩ := hZn j hb hjn G hG hNB
        obtain ⟨h5, -⟩ := W_pos_log hj0n hjn G hR2 hz
        refine ⟨h5, ?_, ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))⟩
        rw [hp, W_eval_one hj0n hjn, ← hp, ← hD]
        field_simp
      have hzpos : 0 < zbar n j := by
        obtain ⟨G, hG, hNB⟩ := exists_good hjn hbad1
        obtain ⟨h5, h6, -⟩ := hgood G hG hNB
        unfold zbar Emu
        refine div_pos (sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨G, hG, ?_⟩) (card_pos' hjn)
        rw [h6]
        exact mul_pos hD0 h5
      have hα : Real.log (zbar n j) - (Real.log D + Λb) ≤ δ n j := by
        have := hMn j hb h4'
        linarith
      set ζ : Bip n → ℝ := fun G => (Z G : ℝ) / zbar n j with hζ
      have hζ0 : ∀ G, 0 ≤ ζ G := fun G => div_nonneg (Nat.cast_nonneg _) hzpos.le
      have hmean : Emu n j (fun G => ζ G - 1) = 0 := by
        have e : ζ = fun G : Bip n => (zbar n j)⁻¹ * (Z G : ℝ) := by
          funext G; simp only [hζ]; ring
        rw [Emu_sub, Emu_const hjn, e, Emu_mul]
        change (zbar n j)⁻¹ * zbar n j - 1 = 0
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
            have h9 : Real.log (ζ G) = Real.log D + Real.log ((Wpoly G p).eval 1) - Real.log (zbar n j) := by
              simp only [hζ]
              rw [h6, Real.log_div (mul_pos hD0 h5).ne' hzpos.ne', Real.log_mul hD0.ne' h5.ne']
            have h10 := (abs_le.1 h7).1
            have h11 := neg_abs_le (Δ G)
            have h12 : Δ G = Ptaylor L n j G - Λb := rfl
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
  have hcard : ((Icc (bsize n) (n - bsize n)).card : ℝ) ≤ n := by
    have : (Icc (bsize n) (n - bsize n)).card ≤ n := by
      rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hsub : Icc (bsize n) (n - bsize n) ⊆ Icc (bsize n) n :=
    Icc_subset_Icc le_rfl (Nat.sub_le _ _)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, ← mul_sum, ← mul_sum]
  have h1 : ((Icc (bsize n) (n - bsize n)).card : ℝ) *
      (Real.sqrt Cd' * Real.sqrt (((n : ℝ)⁻¹) ^ 3)) ≤ 2 * Real.sqrt Cd' * Real.sqrt ((n : ℝ)⁻¹) := by
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    have e : (n : ℝ) * Real.sqrt (((n : ℝ)⁻¹) ^ 3) = Real.sqrt ((n : ℝ)⁻¹) := by
      have h3 : ((n : ℝ)⁻¹) ^ 3 = ((n : ℝ)⁻¹) ^ 2 * (n : ℝ)⁻¹ := by ring
      rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← mul_assoc,
        mul_inv_cancel₀ hn0.ne', one_mul]
    rw [mul_left_comm, e]
    have : 0 ≤ Real.sqrt Cd' * Real.sqrt ((n : ℝ)⁻¹) := by positivity
    linarith
  have h2 : 2 * Real.sqrt CV * ∑ j ∈ Icc (bsize n) (n - bsize n), Real.sqrt (((j : ℝ)⁻¹) ^ 3) ≤
      4 * Real.sqrt CV * (Real.sqrt ((bsize n : ℝ) - 1))⁻¹ := by
    refine (mul_le_mul_of_nonneg_left (sum_inv_sqrt_cube_le hb2 _) (by positivity)).trans_eq ?_
    ring
  have h3 : ∑ j ∈ Icc (bsize n) (n - bsize n), d j ≤
      ∑ j ∈ (Icc (bsize n) n).filter (fun j => 4 * j < n), δ n j := by
    rw [sum_filter]
    exact sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hd0 j
  have h4 : ((Icc (bsize n) (n - bsize n)).card : ℝ) * (2 * (CZ' + CT') * ((n : ℝ) ^ 2)⁻¹) ≤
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

end

end LatinSeq.DenseCase
