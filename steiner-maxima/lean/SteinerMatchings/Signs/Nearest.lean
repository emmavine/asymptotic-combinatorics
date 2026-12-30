module

public import SteinerMatchings.Signs.Products

@[expose] public section

/-! Rounding a phase to two antipodal values. -/

namespace SteinerMatchings.Signs

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {d n : ℕ} {τ η : ℝ} {q : Word d n → ℝ} {φ : Fin n → ℂ}

theorem sign_cases {a : ℝ} (ha : |a| = 1) : a = 1 ∨ a = -1 :=
  sq_eq_one_iff.mp (by rw [← sq_abs, ha, one_pow])

theorem sign_sq {a : ℝ} (ha : |a| = 1) : a ^ 2 = 1 := by rw [← sq_abs, ha, one_pow]

theorem sign_mul {a : ℝ} (ha : |a| = 1) : a * a = 1 := by rw [← sq, sign_sq ha]

theorem sign_dist_sq {a b : ℝ} (ha : |a| = 1) (hb : |b| = 1) :
    (a - b)^2 = 2 * |a - b| := by
  rcases sign_cases ha with rfl | rfl <;> rcases sign_cases hb with rfl | rfl <;> norm_num

theorem entry_unit {σ : Fin n → ℝ} (hu : ∀ z, |σ z| = 1)
    (s : Finset (Fin d)) (x : Word d n) : |entry σ s x| = 1 := by
  simp [entry, abs_prod, hu]

/-- The sign selecting a nearest point of the antipodal pair. -/
def nearest (z b : ℂ) : ℝ := if ‖z - b‖ ≤ ‖z + b‖ then 1 else -1

theorem nearest_unit (z b : ℂ) : |nearest z b| = 1 := by
  unfold nearest
  split <;> simp

theorem antipodal {z b : ℂ} (hz : ‖z‖ = 1) (hb : ‖b‖ = 1) :
    ‖z - b‖^2 + ‖z + b‖^2 = 4 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hz, hb]
  ring

theorem nearest_dist {z b : ℂ} (hz : ‖z‖ = 1) (hb : ‖b‖ = 1) :
    ‖z - b * (nearest z b : ℂ)‖ ≤ ‖z^2 - b^2‖ := by
  have hp := antipodal hz hb
  rw [show z^2 - b^2 = (z - b) * (z + b) by ring, norm_mul]
  unfold nearest
  split_ifs with h
  · rw [Complex.ofReal_one, mul_one]
    apply le_mul_of_one_le_right (norm_nonneg _)
    nlinarith [norm_nonneg (z - b), norm_nonneg (z + b)]
  · rw [Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, sub_neg_eq_add]
    apply le_mul_of_one_le_left (norm_nonneg _)
    nlinarith [norm_nonneg (z - b), norm_nonneg (z + b)]

theorem nearest_target {b : ℂ} (hb : ‖b‖ = 1) {s : ℝ} (hs : |s| = 1) :
    |s - nearest 1 b| ≤ ‖b * (s : ℂ) - 1‖^2 := by
  have hp := antipodal (norm_one (α := ℂ)) hb
  rw [norm_sub_rev]
  unfold nearest
  rcases sign_cases hs with rfl | rfl <;> split_ifs with hh
  · rw [sub_self, abs_zero]; exact sq_nonneg _
  · norm_num
    nlinarith [norm_nonneg (1 - b), norm_nonneg (1 + b)]
  · norm_num
    nlinarith [norm_nonneg (1 - b), norm_nonneg (1 + b)]
  · rw [sub_self, abs_zero]; exact sq_nonneg _

theorem norm_sub_sq_le (a b c : ℂ) : ‖a - c‖^2 ≤ 2 * ‖a - b‖^2 + 2 * ‖b - c‖^2 := by
  have hh : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2, sq_nonneg (‖a - b‖ - ‖b - c‖)]

structure Approximation (φ : Fin n → ℂ) (η : ℝ) where
  center : ℂ
  sign : Fin n → ℝ
  unit : ‖center‖ = 1
  sign_unit : ∀ z, |sign z| = 1
  error : ∑ z, ‖φ z - center * (sign z : ℂ)‖^2 ≤ 32 * η

theorem approximate (h : Scale d n τ η) (hq : DistinctLaw q)
    (hφ : ∀ z, ‖φ z‖ = 1) (hs : (1 - η) * n ≤ ‖∑ z, (φ z)^2‖)
    (hp : (n : ℝ) * av q (fun x => ‖phaseProd φ univ x - 1‖^2) ≤ η) :
    Nonempty (Approximation φ η) := by
  let w := fun z => φ z ^ 2
  have hw (z : Fin n) : ‖w z‖ = 1 := by simp [w, norm_pow, hφ]
  obtain ⟨μ, V, c⟩ := centered_exists h hw hs
  have hV : (n : ℝ) * V ≤ 8 * η := by
    have hh := mul_le_mul_of_nonneg_left (variance_bound h hq hφ c) h.npos.le
    linarith
  have hne : (univ : Finset (Fin n)).Nonempty :=
    card_pos.mp (by simp; have := h.size; have := h.dim; omega)
  obtain ⟨z₀, _, hz₀⟩ := exists_le_of_sum_le (f := fun z => ‖fluct w μ z‖^2)
      (g := fun _ => V) hne (by rw [c.sum_sq]; simp)
  let b := φ z₀
  refine ⟨⟨b, fun z => nearest (φ z) b, hφ z₀, fun z => nearest_unit _ _, ?_⟩⟩
  calc
    _ ≤ ∑ z, (2 * ‖fluct w μ z‖^2 + 2 * V) := by
      apply sum_le_sum
      intro z _
      have hh := norm_sub_sq_le (w z) μ (w z₀)
      rw [norm_sub_rev μ (w z₀)] at hh
      apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (nearest_dist (hφ z) (hφ z₀)) 2)
      exact hh.trans (add_le_add_right (by gcongr; exact hz₀) _)
    _ = 4 * ((n : ℝ) * V) := by
      rw [sum_add_distrib, ← mul_sum, c.sum_sq]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by linarith

namespace Approximation

variable (A : Approximation φ η)

theorem close (h : Scale d n τ η) (z : Fin n) :
    ‖φ z - A.center * (A.sign z : ℂ)‖ ≤ τ := by
  have hh := single_le_sum (f := fun y => ‖φ y - A.center * (A.sign y : ℂ)‖^2)
    (fun i _ => sq_nonneg _) (mem_univ z)
  nlinarith [hh.trans (A.error.trans h.eta_square), h.pos]

theorem phase_unit (z : Fin n) : ‖A.center * (A.sign z : ℂ)‖ = 1 := by
  rw [norm_mul, A.unit, Complex.norm_real, Real.norm_eq_abs, A.sign_unit, one_mul]

end Approximation

end

end SteinerMatchings.Signs
