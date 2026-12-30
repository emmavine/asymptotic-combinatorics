module

public import NearTransversals.Sectors

@[expose] public section

/-! Conditional assembly of the weighted estimate. Every unproved input
is a proposition about a specified test or a specified finite set. -/

namespace NearTransversals

open Finset

noncomputable section

variable {n k : ℕ} {w : Array3 n}

theorem Polystochastic.entry_le_one (hw : Polystochastic w) (i j z : Fin n) :
    w i j z ≤ 1 := by
  calc
    w i j z ≤ ∑ t, w i j t := single_le_sum (fun t _ => hw.nonneg i j t) (mem_univ z)
    _ = 1 := hw.symbol i j

theorem Polystochastic.kappa_le_one (hw : Polystochastic w) (hn : 0 < n) :
    kappa w ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).mpr
  calc
    ∑ i, ∑ j, ∑ z, w i j z ^ 2 ≤ ∑ i, ∑ j, ∑ z, w i j z := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun z _ => ?_
      exact pow_le_of_le_one (hw.nonneg i j z) (hw.entry_le_one i j z) (by decide)
    _ = 1 * (n : ℝ) ^ 2 := by simp [hw.symbol, sq]

theorem Polystochastic.leading_lower (hw : Polystochastic w) (hk : k < n) :
    (1 : ℝ) / 2 ≤ leading w k := by
  have hn : 0 < n := by omega
  have he : kappa w * (k : ℝ)^2 ≤ (n : ℝ)^2 := by
    calc
      _ ≤ 1 * (k : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (hw.kappa_le_one hn) (sq_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact_mod_cast Nat.pow_le_pow_left hk.le 2
  have hdiv : -(1 : ℝ) / 2 ≤ -(kappa w * (k : ℝ)^2) / (2 * (n : ℝ)^2) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ)^2)).mpr
    linarith
  unfold leading
  exact le_trans (by linarith : (1 : ℝ)/2 ≤
    -(kappa w * (k : ℝ)^2) / (2 * (n : ℝ)^2) + 1) (Real.add_one_le_exp _)

theorem weightedMain_eq (w : Array3 n) (k : ℕ) :
    weightedMain w k = latinFactor n k * leading w k := rfl

theorem normalized_relative (hw : Polystochastic w) (hk : k < n) {C : ℝ} (hC : 0 ≤ C)
    (h : |normalized w k - leading w k| ≤ C / Real.sqrt n) :
    RelativeEstimate (2 * C) n (permanent w k) (weightedMain w k) := by
  have hf := latinFactor_pos hk
  have he := hw.leading_lower hk
  have hp : permanent w k = latinFactor n k * normalized w k := by
    unfold normalized
    field_simp
  unfold RelativeEstimate
  rw [hp, weightedMain_eq, ← mul_sub, abs_mul, abs_of_pos hf]
  calc
    _ ≤ latinFactor n k * (C / Real.sqrt n) := mul_le_mul_of_nonneg_left h hf.le
    _ ≤ latinFactor n k * (C / Real.sqrt n) * (2 * leading w k) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring

/-- Two errors of order 1/n and at most 2n sectors of size C/(n√n). -/
theorem sum_sector_bounds {C : ℝ} (hn : 1 ≤ n) (hC : 0 < C)
    (A : Finset (Point n)) (hcard : A.card ≤ 2*n)
    (total lead : ℝ) (err main : ℂ) (term : Point n → ℂ)
    (heq : (total : ℂ) = err + main + ∑ u ∈ A, term u)
    (herr : ‖err‖ ≤ C / n) (hmain : ‖main - (lead : ℂ)‖ ≤ C / n)
    (hterm : ∀ u ∈ A, ‖term u‖ ≤ C / ((n : ℝ) * Real.sqrt n)) :
    |total - lead| ≤ 4 * C / Real.sqrt n := by
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hs : Real.sqrt n ≤ (n : ℝ) := (Real.sqrt_le_left hp.le).mpr (by nlinarith)
  have hc : C / (n : ℝ) ≤ C / Real.sqrt n :=
    div_le_div_of_nonneg_left hC.le (Real.sqrt_pos.mpr hp) hs
  have hsum : ‖∑ u ∈ A, term u‖ ≤ 2 * C / Real.sqrt n := by
    calc
      _ ≤ ∑ u ∈ A, ‖term u‖ := norm_sum_le _ _
      _ ≤ ∑ _u ∈ A, C / ((n : ℝ) * Real.sqrt n) := sum_le_sum hterm
      _ = (A.card : ℝ) * (C / ((n : ℝ) * Real.sqrt n)) := by simp
      _ ≤ 2 * n * (C / ((n : ℝ) * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by field_simp
  have hh : ((total - lead : ℝ) : ℂ) = err + (main - (lead : ℂ)) + ∑ u ∈ A, term u := by
    rw [Complex.ofReal_sub, heq]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hh]
  calc
    _ ≤ ‖err + (main - (lead : ℂ))‖ + ‖∑ u ∈ A, term u‖ := norm_add_le _ _
    _ ≤ (‖err‖ + ‖main - (lead : ℂ)‖) + 2 * C / Real.sqrt n :=
      add_le_add (norm_add_le _ _) hsum
    _ ≤ (C / Real.sqrt n + C / Real.sqrt n) + 2 * C / Real.sqrt n :=
      add_le_add_left (add_le_add (herr.trans hc) (hmain.trans hc)) _
    _ = _ := by ring

variable {sizes : ℕ → ℕ → Prop}

/-- Logical assembly, valid with the same cutoff for every selected size. -/
theorem weighted_of_sectors (p : Parameters) (hsep : Separation p)
    (hext : Extraction sizes p) (hloc : Localization sizes p)
    (hconst : ConstantSector sizes p) (hmix : MixedSector sizes p) :
    WeightedEstimate sizes := by
  have hC := p.pos
  refine ⟨2 * (4 * p.C), by positivity, p.start, p.first, ?_⟩
  intro n hn w hw k hk hs
  obtain ⟨A, hA⟩ := hsep n hn w hw
  apply normalized_relative hw hk (by positivity)
  refine sum_sector_bounds (p.first.trans hn) hC A hA.size _ _ _ _ (part w k p.α)
    (hext n hn w hw k hk hs A hA) (hloc n hn w hw k hk hs A hA)
    (hconst n hn w hw k hk hs) ?_
  intro u hu
  obtain ⟨hz, lam, hε, hstat⟩ := hA.good u hu
  exact hmix n hn w hw k hk hs u hz lam hε hstat

theorem near_of_sectors (p : Parameters) (hsep : Separation p)
    (hext : Extraction NearSize p) (hloc : Localization NearSize p)
    (hconst : ConstantSector NearSize p) (hmix : MixedSector NearSize p) :
    NearEstimate ∧ NearExistence := by
  have h := near_of_weighted (weighted_of_sectors p hsep hext hloc hconst hmix)
  exact ⟨h, existence_of_near h⟩

theorem latin_of_sectors (p : Parameters) (hsep : Separation p)
    (hext : Extraction AllSizes p) (hloc : Localization AllSizes p)
    (hconst : ConstantSector AllSizes p) (hmix : MixedSector AllSizes p) :
    LatinEstimate :=
  latin_of_weighted (weighted_of_sectors p hsep hext hloc hconst hmix)

end

end NearTransversals
