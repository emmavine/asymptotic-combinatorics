module

public import ArcMarginals.Realization.Couplings.Tools

@[expose] public section

/-!
# Mixing with relative error `1/n` after `L/4` steps
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 800000

namespace Realization.Couplings

open Finset Matrix Filter Topology Toolbox Toolbox.Circuits

variable {ρ χ : Type} [Fintype ρ] [Fintype χ] [DecidableEq ρ] [DecidableEq χ] {W : ρ → χ → ℝ}
  {a B D cd : ℝ} {nn : ℕ → ℕ} {n : ℕ}

lemma mixing_sharp (hW : SectorData a B D cd nn n W) (hB : 1 ≤ B) (hD : 1 ≤ D) (hn100 : 100 ≤ n)
    (h : ρ ≃ χ) (hdbl : Dbl (Dm W h)) (t : ℕ) (ht : circL B D n ≤ 4 * t) (x y : ρ) :
    (1 - 1 / (n : ℝ)) / (Fintype.card ρ : ℝ) ≤ (Dm W h ^ t) x y ∧
      (Dm W h ^ t) x y ≤ (1 + 1 / (n : ℝ)) / (Fintype.card ρ : ℝ) := by
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn100
  have hn1' : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hδn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hLlo : (n : ℝ) ^ (B + D + 4) ≤ circL B D n := Nat.le_ceil _
  set A := Dm W h with hAd
  have hA : Dbl A := hdbl
  set m : ℝ := (Fintype.card ρ : ℝ) with hm
  have hm0 : 0 < m := by
    have : 0 < Fintype.card ρ := Fintype.card_pos_iff.2 ⟨x⟩
    rw [hm]; exact_mod_cast this
  set γ : ℝ := (n : ℝ) ^ (-B) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
  have hcontr : ∀ f : ρ → ℝ, ∑ y, f y = 0 →
      ∑ x, (∑ y, A x y * f y) ^ 2 ≤ (1 - γ) * ∑ y, f y ^ 2 := by
    intro f hf
    set k : ρ → ℝ := fun x => ∑ y, A x y * f y with hk
    have hksum : ∑ x, k x = 0 := by
      simp only [hk]
      rw [sum_comm]
      simp only [← sum_mul, hA.col, one_mul, hf]
    obtain ⟨c0, hμ0⟩ := hW.gap k (fun x => f (h.symm x))
    have hL1 : ∑ u, (k u - c0) ^ 2 = ∑ u, k u ^ 2 + m * c0 ^ 2 := by
      have : ∀ u, (k u - c0) ^ 2 = k u ^ 2 - 2 * c0 * k u + c0 ^ 2 := fun u => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hksum, sum_const, card_univ,
        nsmul_eq_mul, ← hm]
      ring
    have hfs : ∑ x : χ, f (h.symm x) = 0 := by
      rw [Equiv.sum_comp h.symm f, hf]
    have hL2 : ∑ x : χ, (f (h.symm x) - c0) ^ 2 = ∑ u, f u ^ 2 + m * c0 ^ 2 := by
      rw [Equiv.sum_comp h.symm (fun u => (f u - c0) ^ 2)]
      have : ∀ u, (f u - c0) ^ 2 = f u ^ 2 - 2 * c0 * f u + c0 ^ 2 := fun u => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, sum_const, card_univ,
        nsmul_eq_mul, ← hm]
      ring
    have hR : ∑ u, ∑ v, W u v * (k u - f (h.symm v)) ^ 2 = ∑ u, f u ^ 2 - ∑ u, k u ^ 2 := by
      have e1 : ∀ u, ∑ v, W u v * (k u - f (h.symm v)) ^ 2 =
          k u ^ 2 * ∑ v, A u v - 2 * k u * ∑ v, A u v * f v + ∑ v, A u v * f v ^ 2 := by
        intro u
        rw [← Equiv.sum_comp h]
        simp only [Equiv.symm_apply_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        show W u (h v) * (k u - f v) ^ 2 = k u ^ 2 * W u (h v) - 2 * k u * (W u (h v) * f v) +
          W u (h v) * f v ^ 2
        ring
      have e2 : ∑ u, ∑ v, A u v * f v ^ 2 = ∑ u, f u ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun v _ => by rw [← sum_mul, hA.col, one_mul]
      have e3 : ∀ u, ∑ v, W u v * (k u - f (h.symm v)) ^ 2 =
          ∑ v, A u v * f v ^ 2 - k u ^ 2 := fun u => by
        rw [e1, hA.row, show ∑ v, A u v * f v = k u from rfl]; ring
      rw [sum_congr rfl fun u _ => e3 u, sum_sub_distrib, e2]
    rw [hL1, hL2, hR] at hμ0
    have h3 : 0 ≤ γ * (m * c0 ^ 2) := by positivity
    have h4 : 0 ≤ γ * ∑ u, k u ^ 2 := mul_nonneg hγ0.le (sum_nonneg fun _ _ => sq_nonneg _)
    show ∑ x, k x ^ 2 ≤ (1 - γ) * ∑ y, f y ^ 2
    nlinarith
  have h3 := mixing hA hγ1 hcontr t x y
  have h4 : (1 - γ) ^ t ≤ ((1 / (n : ℝ)) / m) ^ 2 := by
    have h5 : (1 - γ) ^ t ≤ Real.exp (-((n : ℝ) ^ (D + 4) / 4)) := by
      have h6 : 1 - γ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
      refine (pow_le_pow_left₀ (by linarith) h6 t).trans ?_
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have h7 : (n : ℝ) ^ (B + D + 4) ≤ 4 * t := hLlo.trans (by exact_mod_cast ht)
      have h8 : γ * (n : ℝ) ^ (B + D + 4) = (n : ℝ) ^ (D + 4) := by
        rw [hγ, ← Real.rpow_add hn0]; congr 1; ring
      have h9 := mul_le_mul_of_nonneg_left h7 hγ0.le
      rw [h8] at h9
      linarith
    have hmexp : m ≤ Real.exp ((n : ℝ) ^ D) := by
      have h1 := Real.exp_le_exp.2 hW.size
      rwa [Real.exp_log hm0] at h1
    have h10 : m * n ≤ Real.exp ((n : ℝ) ^ (D + 4) / 8) := by
      have h11 : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
      refine (mul_le_mul hmexp h11 hn0.le (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have h12 : (n : ℝ) ^ (D + 4) = (n : ℝ) ^ D * (n : ℝ) ^ 4 := by
        rw [Real.rpow_add hn0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h13 : (16 : ℝ) ≤ (n : ℝ) ^ 4 :=
        le_trans (by linarith) (le_self_pow₀ hn1' (by norm_num : (4 : ℕ) ≠ 0))
      have h14 : (n : ℝ) ^ D * 16 ≤ (n : ℝ) ^ (D + 4) := by
        rw [h12]; exact mul_le_mul_of_nonneg_left h13 (by positivity)
      have h15 : (n : ℝ) * 16 ≤ (n : ℝ) ^ (D + 4) := by
        have h16 : (16 : ℝ) ≤ (n : ℝ) ^ (D + 3) := by
          refine le_trans (by linarith : (16 : ℝ) ≤ n) ?_
          conv_lhs => rw [← Real.rpow_one n]
          exact Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
        rw [show D + 4 = (D + 3) + 1 by ring, Real.rpow_add hn0 (D + 3), Real.rpow_one,
          mul_comm _ (n : ℝ)]
        exact mul_le_mul_of_nonneg_left h16 hn0.le
      linarith
    refine h5.trans ?_
    have h15 : Real.exp (-((n : ℝ) ^ (D + 4) / 4)) =
        (1 / Real.exp ((n : ℝ) ^ (D + 4) / 8)) ^ 2 := by
      rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [h15]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have e1 : (1 / (n : ℝ)) / m = 1 / (m * n) := by field_simp
    rw [e1]
    exact one_div_le_one_div_of_le (mul_pos hm0 hn0) h10
  have h16 := abs_le_of_sq_le_sq' (h3.trans h4) (div_nonneg hδn0 hm0.le)
  rw [← hm] at h16
  have e1 : (1 - (1 / (n : ℝ))) / m = m⁻¹ - (1 / (n : ℝ)) / m := by rw [inv_eq_one_div, sub_div]
  have e2 : (1 + (1 / (n : ℝ))) / m = m⁻¹ + (1 / (n : ℝ)) / m := by rw [inv_eq_one_div, add_div]
  constructor
  · linarith [h16.1]
  · linarith [h16.2]

end Realization.Couplings
