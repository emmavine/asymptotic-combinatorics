module

public import Variance.Rate.Steps
public import LatinSeq.Dense.Conc

@[expose] public section

/-!
# `StepConcentration`, with an error `O(a^(-1/2))`, `a = n^(1/200)`

The proof of `LatinSeq.DenseCase.stepConcentration`; its majorant is estimated in `majorant_le`.

Origin. That the mean deviation of `Z` has a small sum over the degrees is Proposition B.1 of Mira, preprint
hexagon:2612.02237v1; the proof is different.
-/

namespace Variance.Rate

open Finset Filter Equiv Polynomial LatinSeq LatinSeq.DenseCase
open LatinSeq.Counting (As As_pow As_nonneg tendsto_As)
open scoped Classical Topology

noncomputable section

theorem rpow_half_eq {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

theorem majorant_le {n : ℕ} {Cd' CV Z Dd : ℝ} (Dd0 : 0 ≤ Dd) (Z0 : 0 ≤ Z) (hn : 0 < n) (ha : 4 ≤ As n) :
    2 * Real.sqrt Cd' * Real.sqrt ((n : ℝ)⁻¹) + 4 * Real.sqrt CV * (Real.sqrt ((bsize n : ℝ) - 1))⁻¹ +
      2 * (∑ j ∈ (Icc (bsize n) n).filter (fun j => 4 * j < n),
        Dd * (((n : ℝ) ^ 2)⁻¹ + (j : ℝ) ^ (-(3 / 2 : ℝ)))) + 4 * Z * (n : ℝ)⁻¹ ≤
      (4 * Real.sqrt Cd' + 8 * Real.sqrt CV + 2 * (Dd * 6) + 4 * Z) * As n ^ (-(1 / 2 : ℝ)) := by
  have a0 : 0 < As n := by linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [rpow_half_eq a0.le]
  set y := (Real.sqrt (As n))⁻¹ with hy
  have s0 : 0 < Real.sqrt (As n) := Real.sqrt_pos.2 a0
  have y0 : 0 < y := inv_pos.2 s0
  have an : As n ≤ n := by
    rw [← As_pow n]
    conv_lhs => rw [← pow_one (As n)]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have ysq : y * y = (As n)⁻¹ := by rw [hy, ← mul_inv, Real.mul_self_sqrt a0.le]
  have y1 : y ≤ 1 := by
    rw [hy]; exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))
  have i1 : (n : ℝ)⁻¹ ≤ y := by
    refine (inv_anti₀ a0 an).trans ?_
    rw [← ysq]; exact mul_le_of_le_one_left y0.le y1
  have i2 : Real.sqrt ((n : ℝ)⁻¹) ≤ y := by
    rw [Real.sqrt_inv]
    exact inv_anti₀ s0 (Real.sqrt_le_sqrt an)
  have big : As n / 4 ≤ (bsize n : ℝ) - 1 := by
    have h : (As n) < (bsize n : ℝ) + 1 := Nat.lt_floor_add_one (As n)
    linarith
  have i3 : (Real.sqrt ((bsize n : ℝ) - 1))⁻¹ ≤ 2 * y := by
    have h : Real.sqrt (As n) / 2 ≤ Real.sqrt ((bsize n : ℝ) - 1) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt a0.le]; linarith
    refine (inv_anti₀ (by positivity) h).trans (le_of_eq ?_)
    rw [hy, inv_div]; ring
  have b2 : 2 ≤ bsize n := by
    have : (1 : ℝ) < bsize n := by linarith
    exact_mod_cast this
  have i4 : ∑ j ∈ (Icc (bsize n) n).filter (fun j => 4 * j < n), Dd * (((n : ℝ) ^ 2)⁻¹ + (j : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      Dd * (6 * y) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ Dd0
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
      add_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    have c : ((Icc (bsize n) n).card : ℝ) ≤ n := by
      have : (Icc (bsize n) n).card ≤ n := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have t1 : ((Icc (bsize n) n).card : ℝ) * ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ := by
      refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
      field_simp
    have t2 : ∑ j ∈ Icc (bsize n) n, (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * (Real.sqrt ((bsize n : ℝ) - 1))⁻¹ := by
      refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (sum_inv_sqrt_cube_le b2 n)
      have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      rw [Real.sqrt_eq_rpow, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul j0,
        Real.rpow_neg j0]
      norm_num
    linarith
  have m1 := mul_le_mul_of_nonneg_left i2 (show 0 ≤ 2 * Real.sqrt Cd' by positivity)
  have m2 := mul_le_mul_of_nonneg_left i3 (show 0 ≤ 4 * Real.sqrt CV by positivity)
  have m3 := mul_le_mul_of_nonneg_left i1 (show 0 ≤ 4 * Z by positivity)
  have z : 0 ≤ Real.sqrt Cd' * y := by positivity
  have e : (4 * Real.sqrt Cd' + 8 * Real.sqrt CV + 2 * (Dd * 6) + 4 * Z) * y =
      4 * (Real.sqrt Cd' * y) + 8 * (Real.sqrt CV * y) + 2 * (Dd * (6 * y)) + 4 * Z * y := by ring
  rw [e]
  linarith

theorem stepConcentration : Rate.StepConcentration := by
  intro hNT hZF hTV hDM hMU
  obtain ⟨η, hη, L1, CZ, hZ⟩ := hZF
  obtain ⟨L2, hD⟩ := hDM
  obtain ⟨L3, hM⟩ := hMU
  set L := max L1 (max L2 L3) with hL
  obtain ⟨Cd, hd⟩ := hD L ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Dd, Dd0, hMn0⟩ := hM L ((le_max_right _ _).trans (le_max_right _ _))
  set δ : ℕ → ℕ → ℝ := fun n j => Dd * (((n : ℝ) ^ 2)⁻¹ + (j : ℝ) ^ (-(3 / 2 : ℝ))) with hδdef
  have hδ0 : ∀ n j, 0 ≤ δ n j := fun n j =>
    mul_nonneg Dd0 (add_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hMn : ∀ᶠ n in atTop, ∀ j, bsize n ≤ j → 4 * j < n →
      Real.log (zbar n j) ≤ Real.log ((n.factorial : ℝ) * pdens n j ^ n) + Emu n j (Ptaylor L n j) + δ n j := hMn0
  obtain ⟨CV, hCV0, hV⟩ := hTV L
  obtain ⟨CT, hT⟩ := hNT 2 two_pos 2
  set CZ' : ℝ := |CZ| with hCZ'
  set CT' : ℝ := |CT| with hCT'
  set Cd' : ℝ := |Cd| with hCd'
  refine ⟨4 * Real.sqrt Cd' + 8 * Real.sqrt CV + 2 * (Dd * 6) + 4 * (CZ' + CT'), ?_⟩
  have hlim : Tendsto (fun n => (bsize n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop.comp tendsto_bsize)
  have hsmall : ∀ᶠ n : ℕ in atTop, CT' + 1 ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hZ L (le_max_left _ _), hd, hMn, hV, hT, hlim.eventually_ge_atTop 2, hsmall,
    tendsto_bsize.eventually_ge_atTop 2, eventually_ge_atTop 1, tendsto_As.eventually_ge_atTop 4]
    with n hZn hdn hMn hVn hTn h2 hbig hb2 h1n ha4
  refine le_trans ?_ (majorant_le (Cd' := Cd') (CV := CV) (Z := CZ' + CT') Dd0 (by positivity) (by omega) ha4)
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
  simp only [hδdef] at h3
  linarith

end

end Variance.Rate
