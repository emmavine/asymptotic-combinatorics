module

public import ProperPlex.Choice.Balls

@[expose] public section

namespace ProperPlex.Transfer
open Finset
open scoped ComplexConjugate

variable {H : Type} [AddCommGroup H] [Fintype H] (R : Balls H) (C : Characters H)

namespace Characters

noncomputable def coeff (A : Finset H) (a : H) : ℂ := ∑ x ∈ A, C.phase a x

theorem coeff_zero (A : Finset H) : C.coeff A 0 = A.card := by
  simp [coeff,C.trivial]

theorem subset_bound {A B : Finset H} (h : A ⊆ B) (a : H) :
    ‖C.coeff B a - C.coeff A a‖ ≤ (B.card : ℝ) - A.card := by
  classical
  unfold coeff
  rw [← sum_sdiff_eq_sub h]
  apply (norm_sum_le _ _).trans
  simp [C.norm, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]

open scoped Classical in
theorem shift_bound {i : ℕ} {t : H} (ht : R.mem 1 t) (a : H) :
    ‖C.coeff (R.level (i+1)) a - C.phase a t * C.coeff (R.level i) a‖ ≤
      ((R.level (i+1)).card : ℝ) - (R.level i).card := by
  have hinj : Function.Injective (fun y : H => t + y) := fun _ _ h => add_left_cancel h
  have hsub : (R.level i).image (fun y => t + y) ⊆ R.level (i+1) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [add_comm t y]
    exact R.mem_level.mpr (R.add (R.mem_level.mp hy) ht)
  have he := C.subset_bound hsub a
  rw [card_image_of_injective _ hinj] at he
  unfold coeff at he ⊢
  rw [sum_image hinj.injOn] at he
  simp_rw [C.add, ← mul_sum] at he
  exact he

theorem peak_bound {i : ℕ}
    (hi : 4 * (R.level (i+1)).card ≤ 5 * (R.level i).card)
    {t a : H} (ht : R.mem 1 t) (ha : (C.phase a t).re ≤ 0) :
    ‖C.coeff (R.level i) a‖ ≤ (R.level i).card / (2 : ℝ) := by
  have hc : 4 * ((R.level (i+1)).card : ℝ) ≤ 5 * (R.level i).card := by
    exact_mod_cast hi
  have hu : 1 ≤ ‖(1 : ℂ) - C.phase a t‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hsub : R.level i ⊆ R.level (i+1) := fun x hx =>
    R.mem_level.mpr (R.mono (Nat.le_succ i) (R.mem_level.mp hx))
  let z := C.coeff (R.level i) a
  let w := C.coeff (R.level (i+1)) a
  calc
    ‖z‖ ≤ ‖(1 : ℂ) - C.phase a t‖ * ‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hu
    _ = ‖z - C.phase a t * z‖ := by rw [← norm_mul, sub_mul, one_mul]
    _ ≤ ‖z - w‖ + ‖w - C.phase a t * z‖ := by
      simpa only [dist_eq_norm] using dist_triangle z w (C.phase a t * z)
    _ ≤ _ := by
      rw [norm_sub_rev z w]
      have h₀ := C.subset_bound hsub a
      have h₁ := C.shift_bound R (i := i) ht a
      dsimp [w,z]
      linarith

end Characters

end ProperPlex.Transfer
