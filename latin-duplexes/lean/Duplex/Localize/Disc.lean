module

public import Duplex.Words.Sector
public import NearTransversals.Rescale
public import NearTransversals.RootFilter

@[expose] public section

/-!
# The parts of the test of a given perpendicular degree

The part of degree `l` is a Fourier coefficient of the test on the circle of radius `R` in the perpendicular directions. Hence it is
at most `R ^ (-l)` times the maximum of the test on this circle, for every `R > 0`.
-/

namespace Duplex.Localize
open Finset Duplex.Words NearTransversals
open scoped BigOperators Classical ComplexConjugate

noncomputable section

variable {n K : ℕ} {u z : Point n}

/-- The part of perpendicular degree `l` in the direction `u`. -/
def slab (u : Point n) (l : ℕ) (z : Point n) : ℂ := ∑ S : Choices n with ∑ i, #(S i) = l, piece u S z

/-- The point with the perpendicular part multiplied by `s`. -/
abbrev dilate (u : Point n) (s : ℂ) (z : Point n) : Point n := turn u (fun _ => s) z

lemma choice_lt (S : Choices n) : ∑ i, #(S i) < 3 * n + 1 := by
  have : ∑ i, #(S i) ≤ ∑ _i : Fin 3, n := sum_le_sum fun i _ => by simpa using (S i).card_le_univ
  simp at this; omega

lemma piece_dilate (hu : UnitBlocks u) (S : Choices n) (s : ℂ) (z : Point n) :
    piece u S (dilate u s z) = s ^ (∑ i, #(S i)) * piece u S z := by
  rw [dilate, piece_degree hu S, character3, prod_pow_eq_pow_sum]

lemma test_dilate (hu : UnitBlocks u) (s : ℂ) (z : Point n) :
    test (dilate u s z) = ∑ S : Choices n, s ^ (∑ i, #(S i)) * piece u S z := by
  rw [test_pieces u]
  exact sum_congr rfl fun S _ => piece_dilate hu S s z

lemma sectorTotal_slabs (K : ℕ) (u z : Point n) : sectorTotal K u z = ∑ l ∈ range (K + 1), slab u l z := by
  rw [sectorTotal]
  simp only [slab]
  rw [← sum_fiberwise_of_maps_to (g := fun S : Choices n => ∑ i, #(S i)) (t := range (K + 1))
    (fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2))]
  refine sum_congr rfl fun l hl => sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [mem_filter, mem_univ, true_and, mem_range] at hl ⊢
  omega

lemma test_slabs (u z : Point n) : test z = ∑ l ∈ range (3 * n + 1), slab u l z := by
  rw [test_pieces u]
  simp only [slab]
  exact (sum_fiberwise_of_maps_to (g := fun S : Choices n => ∑ i, #(S i))
    (fun S _ => mem_range.mpr (choice_lt S)) _).symm

/-- **The estimate on a circle.** -/
theorem slab_le (hu : UnitBlocks u) {R M : ℝ} (hR : 0 < R) (hM : ∀ s : ℂ, ‖s‖ = R → ‖test (dilate u s z)‖ ≤ M) (l : ℕ) :
    R ^ l * ‖slab u l z‖ ≤ M := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM (R : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]))
  rcases lt_or_ge l (3 * n + 1) with hl | hl
  · have h := coefficient_bound (univ : Finset (Choices n)) (fun S => ∑ i, #(S i))
      (fun S => (R : ℂ) ^ (∑ i, #(S i)) * piece u S z) (fun S _ => choice_lt S) hl (M := M) (fun s hs => by
        have := hM (s * R) (by rw [norm_mul, hs, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR])
        rw [test_dilate hu] at this
        convert this using 2
        exact sum_congr rfl fun S _ => by rw [mul_pow, mul_assoc])
    have e : ∑ S : Choices n with ∑ i, #(S i) = l, (R : ℂ) ^ (∑ i, #(S i)) * piece u S z = (R : ℂ) ^ l * slab u l z := by
      rw [slab, mul_sum]
      exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2]
    rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at h
    exact h
  · have : slab u l z = 0 := by
      refine sum_eq_zero fun S hS => ?_
      have := choice_lt S
      have := (mem_filter.mp hS).2
      omega
    rw [this, norm_zero, mul_zero]; exact M0

/-- The sector with `R ≤ 1`. -/
theorem sectorTotal_le (hu : UnitBlocks u) {R M : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hM : ∀ s : ℂ, ‖s‖ = R → ‖test (dilate u s z)‖ ≤ M) (K : ℕ) :
    ‖sectorTotal K u z‖ ≤ (K + 1) * ((R ^ K)⁻¹ * M) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM (R : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]))
  rw [sectorTotal_slabs]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((R ^ K)⁻¹ * M) fun l hl => ?_).trans_eq ?_)
  · have hl' : l ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h := slab_le hu hR hM l
    have p := pow_pos hR l
    rw [mul_comm, ← le_div_iff₀ p, div_eq_inv_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hR K) (pow_le_pow_of_le_one hR.le hR1 hl')) M0)
  · rw [card_range, nsmul_eq_mul]; push_cast; ring

/-- The remainder with `R ≥ 1`. -/
theorem remainder_le (hu : UnitBlocks u) {R M : ℝ} (hR : 1 ≤ R)
    (hM : ∀ s : ℂ, ‖s‖ = R → ‖test (dilate u s z)‖ ≤ M) (K : ℕ) :
    ‖test z - sectorTotal K u z‖ ≤ (3 * n + 1) * ((R ^ K)⁻¹ * M) := by
  have hR0 : 0 < R := by linarith
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM (R : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]))
  have X0 : 0 ≤ (R ^ K)⁻¹ * M := by positivity
  have e : test z - sectorTotal K u z = ∑ l ∈ range (3 * n + 1) with K < l, slab u l z := by
    have h1 := test_slabs u z
    have h2 : ∑ l ∈ range (K + 1), slab u l z = ∑ l ∈ range (3 * n + 1) with ¬ K < l, slab u l z := by
      symm
      refine sum_subset (fun l hl => ?_) fun l hl hl' => ?_
      · simp only [mem_filter, mem_range] at hl ⊢; omega
      · refine sum_eq_zero fun S hS => ?_
        have h3 := choice_lt S
        have h4 := (mem_filter.mp hS).2
        simp only [mem_filter, mem_range] at hl hl'
        omega
    rw [sectorTotal_slabs, h2, h1, ← sum_filter_add_sum_filter_not (range (3 * n + 1)) (fun l => K < l), add_sub_cancel_right]
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((R ^ K)⁻¹ * M) fun l hl => ?_).trans ?_)
  · have hl' : K ≤ l := (mem_filter.mp hl).2.le
    have h := slab_le hu hR0 hM l
    have p := pow_pos hR0 l
    rw [mul_comm, ← le_div_iff₀ p, div_eq_inv_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hR0 K) (pow_le_pow_right₀ hR hl')) M0)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ X0
    have := (card_filter_le (range (3 * n + 1)) (fun l => K < l)).trans_eq (card_range _)
    exact_mod_cast this

/-! ### Multiplication of the blocks by constants -/

lemma rescale_perp (c : Fin 3 → ℂ) (u z : Point n) (i : Fin 3) : perp u (rescale c z) i = c i • perp u z i := by
  funext x
  simp only [perp, Pi.sub_apply, block, parallelPart, rescale_overlap, rescale, Pi.smul_apply, smul_eq_mul]; ring

lemma rescale_parallel (c : Fin 3 → ℂ) (u z : Point n) (i : Fin 3) :
    parallelPart u (rescale c z) i = c i • parallelPart u z i := by
  funext x
  simp only [parallelPart, rescale_overlap, Pi.smul_apply, smul_eq_mul]; ring

lemma rescale_total (c : Fin 3 → ℂ) (K : ℕ) (u z : Point n) :
    sectorTotal K u (rescale c z) = (∏ i, c i) ^ n * sectorTotal K u z := by
  simp only [sectorTotal, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [piece, piece, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [rescale_perp, rescale_parallel, selection_scale, ← pow_add, Nat.add_sub_of_le (by simpa using (S i).card_le_univ)]

end

end Duplex.Localize
