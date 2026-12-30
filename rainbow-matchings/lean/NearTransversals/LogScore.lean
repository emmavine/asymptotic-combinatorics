module

public import NearTransversals.RowProcess
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Convexity turns the row-by-row mean gains into a bound for one fixed word. -/

namespace NearTransversals.Reveal

open Finset Real
open scoped BigOperators Classical

noncomputable section

theorem exp_expect_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    exp (𝔼 x, f x) ≤ 𝔼 x, exp (f x) := by
  let m := 𝔼 x, f x
  have hh (x : Ω) : exp m * (f x - m + 1) ≤ exp (f x) := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos m).le).trans_eq ?_
    rw [← exp_add, add_sub_cancel]
  have he := expect_le_expect (s := univ) (fun x _ => hh x)
  rw [← mul_expect, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    Fintype.expect_const, show (𝔼 x, f x) = m from rfl, sub_self, zero_add, mul_one] at he
  exact he

def width (k : ℕ) := if k = 1 then 1 else 2

def active (k : ℕ) := if k = 1 then 0 else 1

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]
    {β R : ℝ} {D : L → ℝ} {A : I → Finset L} {i : I} {k : ℕ}

def score (β R : ℝ) (k : ℕ) (A : I → Finset L) (σ : Ranking I) (i : I) :=
  earn k A σ i * log β⁻¹ + flag (Extra k A σ i) * log R

theorem earn_mean (ha : Short A) (hs : Shape k (A i)) :
    (width k:ℝ) ≤ (𝔼 σ : Ranking I, (earn k A σ i:ℝ)) ∧
    (width k:ℝ) + (active k:ℝ)/6 ≤
      (𝔼 σ : Ranking I, (earn k A σ i:ℝ)) + (𝔼 σ : Ranking I, flag (Extra k A σ i)) := by
  by_cases hr : Repeated k (A i)
  · have hh : (2:ℝ) ≤ 𝔼 σ : Ranking I, (earn k A σ i:ℝ) := by
      apply mean_ge_const
      intro σ
      rw [earn, if_pos hr]
      exact_mod_cast Nat.le_add_right 2 _
    have hb : (1:ℝ) ≤ 𝔼 σ : Ranking I, flag (Extra k A σ i) :=
      mean_ge_const fun _ => (flag_pos (Or.inl hr)).ge
    simp only [width, active, if_neg hr.1.ne', Nat.cast_ofNat, Nat.cast_one]
    exact ⟨hh,by linarith⟩
  have he : (A i).card = k := hs.2.2.resolve_right hr
  have hh : (𝔼 σ : Ranking I, (earn k A σ i:ℝ)) = meanGain A i := by
    simp only [earn, if_neg hr, meanGain]
  have hb : meanBonus A i ≤ 𝔼 σ : Ranking I, flag (Extra k A σ i) :=
    expect_le_expect fun _ _ => flag_mono Or.inr
  rw [hh]
  have hk := hs.1
  have hk' := hs.2.1
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl | rfl | rfl
  · have hu := gain_short_le (show (A i).card ≤ 2 by omega)
    rw [he, Nat.cast_one] at hu
    norm_num [width, active]
    exact ⟨hu, by linarith [meanBonus_nonneg A i]⟩
  · have hu := gain_short_le he.le
    rw [he, Nat.cast_ofNat] at hu
    norm_num [width, active]
    exact ⟨hu, by linarith [gain_pair he]⟩
  · obtain ⟨hu,hv⟩ := gain_triple ha he
    norm_num [width, active]
    exact ⟨hu, by linarith⟩

theorem Charge.log_le (h : Charge β R D) : log R ≤ log β⁻¹ :=
  log_le_log h.rpos (by rw [← one_div]; exact (le_div_iff₀ h.pos).2 h.small)

theorem Charge.mean_log (h : Charge β R D) (ha : Short A) (hs : Shape k (A i)) :
    width k * log β⁻¹ + active k * (log R / 6) ≤ 𝔼 σ : Ranking I, score β R k A σ i := by
  obtain ⟨h1,h2⟩ := earn_mean ha hs
  simp only [score, expect_add_distrib, ← expect_mul]
  linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h.log_le),
    mul_le_mul_of_nonneg_right h2 (log_nonneg h.one)]

theorem Charge.exp_score (h : Charge β R D) (σ : Ranking I) (A : I → Finset L)
    (k : ℕ) (i : I) :
    exp (score β R k A σ i) =
      (β⁻¹)^(earn k A σ i) * (if Extra k A σ i then R else 1) := by
  rw [score, exp_add, exp_nat_mul, exp_log (inv_pos.mpr h.pos)]
  by_cases he : Extra k A σ i
  · rw [flag_pos he, one_mul, exp_log h.rpos, if_pos he]
  · rw [flag_neg he, zero_mul, exp_zero, if_neg he]

theorem Charge.lower [Fintype L] (h : Charge β R D) {K : I → ℕ} (ha : Ordinary K A) :
    (β⁻¹)^(∑ i, width (K i)) * exp (log R/6)^(∑ i, active (K i)) ≤
      𝔼 σ : Ranking I, exp (∑ i, score β R (K i) A σ i) := by
  let _ : Nonempty (Ranking I) := ⟨Fintype.equivFin I⟩
  have hp := inv_pos.mpr h.pos
  have he := sum_le_sum (s := univ) fun i _ => h.mean_log ha.short (ha i)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← Nat.cast_sum, ← Nat.cast_sum,
    ← expect_sum_comm] at he
  have hb := (exp_le_exp.mpr he).trans (exp_expect_le _)
  rw [exp_add, exp_nat_mul, exp_log hp, exp_nat_mul] at hb
  exact hb

end

end NearTransversals.Reveal
