module

public import Mathlib

@[expose] public section

/-!
# The least mean under a bounded change of density

For a probability `μ` on a finite set `s` and `R ≥ 1`, `low s μ R z` is the least mean of `z` under the probabilities `ν ≤ R μ`.
It is concave in `z`. If `z` has mean zero, `low` is not positive, and the part of `z` below `low` has a small mean.
-/

namespace Duplex.Plan
open Finset

noncomputable section

variable {E : Type} [DecidableEq E] {s : Finset E} {μ : E → ℝ} {R : ℝ}

/-- Probabilities on `s` of density at most `R` with respect to `μ`. -/
def Admissible (s : Finset E) (μ : E → ℝ) (R : ℝ) : Set (E → ℝ) :=
  Set.Icc 0 (fun e => if e ∈ s then R * μ e else 0) ∩ {ν | ∑ e ∈ s, ν e = 1}

/-- The least mean of `z` under the admissible probabilities. -/
def low (s : Finset E) (μ : E → ℝ) (R : ℝ) (z : E → ℝ) : ℝ :=
  sInf ((fun ν : E → ℝ => ∑ e ∈ s, ν e * z e) '' Admissible s μ R)

theorem admissible_iff {ν : E → ℝ} : ν ∈ Admissible s μ R ↔
    (∀ e, 0 ≤ ν e) ∧ (∀ e ∈ s, ν e ≤ R * μ e) ∧ (∀ e ∉ s, ν e = 0) ∧ ∑ e ∈ s, ν e = 1 := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun e he => by simpa [he] using h2 e, fun e he => ?_, h3⟩
    exact le_antisymm (by simpa [he] using h2 e) (h1 e)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, fun e => ?_⟩, h4⟩
    by_cases he : e ∈ s
    · simpa [he] using h2 e he
    · simp [he, h3 e he]

theorem admissible_compact [Fintype E] : IsCompact (Admissible s μ R) :=
  isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

/-- A density `t` on `s`, as an admissible probability. -/
theorem admissible_density (hμ : ∀ e ∈ s, 0 ≤ μ e) {t : E → ℝ} (h0 : ∀ e ∈ s, 0 ≤ t e) (h1 : ∀ e ∈ s, t e ≤ R)
    (h : ∑ e ∈ s, t e * μ e = 1) : (fun e => if e ∈ s then t e * μ e else 0) ∈ Admissible s μ R := by
  refine admissible_iff.mpr ⟨fun e => ?_, fun e he => ?_, fun e he => if_neg he, ?_⟩
  · by_cases he : e ∈ s
    · simpa [he] using mul_nonneg (h0 e he) (hμ e he)
    · simp [he]
  · simpa [he] using mul_le_mul_of_nonneg_right (h1 e he) (hμ e he)
  · rw [← h]
    exact sum_congr rfl fun e he => if_pos he

theorem self_admissible (hμ : ∀ e ∈ s, 0 ≤ μ e) (h1 : ∑ e ∈ s, μ e = 1) (hR : 1 ≤ R) :
    (fun e => if e ∈ s then 1 * μ e else 0) ∈ Admissible s μ R :=
  admissible_density hμ (fun _ _ => zero_le_one) (fun _ _ => hR) (by simpa using h1)

theorem exists_low [Fintype E] (hμ : ∀ e ∈ s, 0 ≤ μ e) (h1 : ∑ e ∈ s, μ e = 1) (hR : 1 ≤ R) (z : E → ℝ) :
    ∃ ν ∈ Admissible s μ R, low s μ R z = ∑ e ∈ s, ν e * z e := by
  have hc : IsCompact ((fun ν : E → ℝ => ∑ e ∈ s, ν e * z e) '' Admissible s μ R) :=
    admissible_compact.image (by fun_prop)
  obtain ⟨ν, hν, h⟩ := hc.sInf_mem ⟨_, _, self_admissible hμ h1 hR, rfl⟩
  exact ⟨ν, hν, h.symm⟩

theorem low_le [Fintype E] (z : E → ℝ) {ν : E → ℝ} (hν : ν ∈ Admissible s μ R) :
    low s μ R z ≤ ∑ e ∈ s, ν e * z e :=
  csInf_le (admissible_compact.image (by fun_prop)).bddBelow ⟨ν, hν, rfl⟩

theorem low_density [Fintype E] (hμ : ∀ e ∈ s, 0 ≤ μ e) {t : E → ℝ} (h0 : ∀ e ∈ s, 0 ≤ t e) (h1 : ∀ e ∈ s, t e ≤ R)
    (h : ∑ e ∈ s, t e * μ e = 1) (z : E → ℝ) : low s μ R z ≤ ∑ e ∈ s, t e * μ e * z e := by
  refine (low_le z (admissible_density hμ h0 h1 h)).trans_eq (sum_congr rfl fun e he => ?_)
  rw [if_pos he]

theorem low_nonpos [Fintype E] (hμ : ∀ e ∈ s, 0 ≤ μ e) (h1 : ∑ e ∈ s, μ e = 1) (hR : 1 ≤ R) {z : E → ℝ}
    (hz : ∑ e ∈ s, μ e * z e = 0) : low s μ R z ≤ 0 := by
  have := low_density (t := fun _ => 1) hμ (fun _ _ => zero_le_one) (fun _ _ => hR) (by simpa using h1) z
  simpa [hz] using this

theorem low_concave [Fintype E] (hμ : ∀ e ∈ s, 0 ≤ μ e) (h1 : ∑ e ∈ s, μ e = 1) (hR : 1 ≤ R) :
    ConcaveOn ℝ Set.univ (low s μ R) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  obtain ⟨ν, hν, h⟩ := exists_low hμ h1 hR (a • x + b • y)
  have hx := mul_le_mul_of_nonneg_left (low_le x hν) ha
  have hy := mul_le_mul_of_nonneg_left (low_le y hν) hb
  rw [h, smul_eq_mul, smul_eq_mul]
  refine (add_le_add hx hy).trans_eq ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The part below the least mean is small in mean. -/
theorem excess_le [Fintype E] (hμ : ∀ e ∈ s, 0 ≤ μ e) (h1 : ∑ e ∈ s, μ e = 1) (hR : 1 < R) {z : E → ℝ}
    (hz : ∑ e ∈ s, μ e * z e = 0) :
    ∑ e ∈ s, μ e * max (low s μ R z - z e) 0 ≤ -low s μ R z / (R - 1) := by
  set m := low s μ R z with hm
  have hm0 : m ≤ 0 := low_nonpos hμ h1 hR.le hz
  have hR1 : 0 < R - 1 := by linarith
  set A := {e ∈ s | z e < m} with hA
  set q := ∑ e ∈ A, μ e with hq
  set k := ∑ e ∈ A, μ e * z e with hk
  have hq0 : 0 ≤ q := sum_nonneg fun e he => hμ e (mem_filter.mp he).1
  have hl : ∑ e ∈ s, μ e * max (m - z e) 0 = m * q - k := by
    rw [hq, hk, mul_sum, ← sum_sub_distrib, hA, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rw [max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), mul_zero]
  rw [hl]
  rcases le_or_gt 1 (R * q) with h | h
  · have hq1 : 0 < q := lt_of_le_of_ne hq0 fun h0 => by rw [← h0] at h; norm_num at h
    have h2 : (1 : ℝ) / q ≤ R := by rwa [div_le_iff₀ hq1]
    have h3 := low_density (R := R) (t := fun e => if e ∈ A then 1 / q else 0) hμ
      (fun e _ => by split_ifs <;> positivity) (fun e _ => by split_ifs <;> linarith) (by
        simp only [ite_mul, zero_mul, ← sum_filter]
        rw [show ({e ∈ s | e ∈ A}) = A by ext e; simp only [mem_filter, hA]; tauto, ← mul_sum, ← hq]
        field_simp) z
    have h4 : ∑ e ∈ s, (if e ∈ A then 1 / q else 0) * μ e * z e = k / q := by
      simp only [ite_mul, zero_mul, ← sum_filter]
      rw [show ({e ∈ s | e ∈ A}) = A by ext e; simp only [mem_filter, hA]; tauto, hk, sum_div]
      exact sum_congr rfl fun e _ => by ring
    rw [h4, ← hm, le_div_iff₀ hq1] at h3
    exact (sub_nonpos.mpr h3).trans (div_nonneg (by linarith) hR1.le)
  · have hq1 : q ≤ 1 := by
      rw [← h1]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e he _ => hμ e he
    have h3 := low_density (R := R) (t := fun e => 1 + (R - 1) * ((if e ∈ A then 1 else 0) - q)) hμ
      (fun e _ => by split_ifs <;> nlinarith) (fun e _ => by split_ifs <;> nlinarith [mul_nonneg hR1.le hq0]) (by
        have : ∀ e ∈ s, (1 + (R - 1) * ((if e ∈ A then 1 else 0) - q)) * μ e =
            (1 - (R - 1) * q) * μ e + (R - 1) * (if e ∈ A then μ e else 0) := fun e _ => by
          split_ifs <;> ring
        rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, h1, ← sum_filter,
          show ({e ∈ s | e ∈ A}) = A by ext e; simp only [mem_filter, hA]; tauto, ← hq]
        ring) z
    have h4 : ∑ e ∈ s, (1 + (R - 1) * ((if e ∈ A then 1 else 0) - q)) * μ e * z e = (R - 1) * k := by
      have : ∀ e ∈ s, (1 + (R - 1) * ((if e ∈ A then 1 else 0) - q)) * μ e * z e =
          (1 - (R - 1) * q) * (μ e * z e) + (R - 1) * (if e ∈ A then μ e * z e else 0) := fun e _ => by
        split_ifs <;> ring
      rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, hz, ← sum_filter,
        show ({e ∈ s | e ∈ A}) = A by ext e; simp only [mem_filter, hA]; tauto, ← hk]
      ring
    rw [h4, ← hm] at h3
    rw [le_div_iff₀ hR1]
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.mpr hm0) hq0) hR1.le]

end

end Duplex.Plan
