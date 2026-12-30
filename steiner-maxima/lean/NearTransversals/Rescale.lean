module

public import NearTransversals.MarkedTensor

@[expose] public section

/-! Block normalization, with a choice of unit vector also for zero blocks. -/

namespace NearTransversals

open Finset Prox

noncomputable section

variable {n : ℕ}

def rescale (c : Fin 3 → ℂ) (z : Point n) : Point n := fun i => c i.1 * z i

theorem rescale_overlap (c : Fin 3 → ℂ) (u z : Point n) (i : Fin 3) :
    overlap u (rescale c z) i = c i * overlap u z i := by
  simp only [overlap, rescale, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem rescale_form (c : Fin 3 → ℂ) (w : Array3 n) (z : Point n) :
    form w (rescale c z) = (∏ i, c i) * form w z := by
  rw [form, form, Fin.prod_univ_three, ← mul_div_assoc]
  simp only [mul_sum, rescale]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rescale_free (c : Fin 3 → ℂ) (z : Point n) :
    freeForm (rescale c z) = (∏ i, c i) * freeForm z := by
  simp only [freeForm, rescale_overlap, prod_mul_distrib]

theorem rescale_marked (c : Fin 3 → ℂ) (w : Array3 n) (ζ : ℂ) (z : Point n) :
    marked w ζ (rescale c z) = (∏ i, c i) * marked w ζ z := by
  rw [marked, marked, rescale_free, rescale_form]
  ring

theorem rescale_test (c : Fin 3 → ℂ) (z : Point n) :
    test (rescale c z) = (∏ i, c i)^n * test z := by
  rw [test, test, ← prod_pow, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← show ∏ _ : Fin n, c i = c i^n by simp, ← prod_mul_distrib]
  exact prod_congr rfl fun x _ => by simp only [rescale]; ring

theorem rescale_sector (c : Fin 3 → ℂ) (α : ℝ) (u z : Point n) :
    sector α u (rescale c z) = (∏ i, c i)^n * sector α u z := by
  rw [sector, sector, ← prod_pow, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  rw [← show ∏ _ : Fin n, c i = c i^n by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro x _
  simp only [parallelPart, rescale_overlap, rescale]
  split <;> ring

theorem rescale_residual (c : Fin 3 → ℂ) (α : ℝ) (A : Finset (Point n)) (z : Point n) :
    residual α A (rescale c z) = (∏ i, c i)^n * residual α A z := by
  simp only [residual, rescale_test, rescale_sector, mul_sub, mul_sum]

theorem product_mean {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∏ i, x i ≤ ((∑ i, x i) / Fintype.card ι)^Fintype.card ι := by
  let t := (∑ i, x i) / Fintype.card ι
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hs : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => hx i
  rcases hs.eq_or_lt with h0 | hp
  · have hzero := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) => hx i)).mp h0.symm
    rw [prod_eq_zero (mem_univ (Classical.arbitrary ι)) (hzero _ (mem_univ _))]
    exact pow_nonneg (div_nonneg hs hn.le) _
  have ht : 0 < t := div_pos hp hn
  have hu : ∑ i, (x i/t - 1) = 0 := by
    rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_one]
    unfold t
    field_simp
    ring
  calc
    _ ≤ ∏ i, t * Real.exp (x i/t - 1) := by
      apply prod_le_prod₀ (fun i _ => hx i)
      intro i _
      rw [mul_comm, ← div_le_iff₀ ht]
      linarith [Real.add_one_le_exp (x i/t-1)]
    _ = _ := by rw [prod_mul_distrib, ← Real.exp_sum, hu, Real.exp_zero, mul_one,
      prod_const, card_univ]

def lengths (z : Point n) (i : Fin 3) : ℝ := ‖writeVec (block z i)‖

theorem lengths_sq (z : Point n) : ∑ i, (lengths z i)^2 = ‖writeVec z‖^2 := by
  simp only [lengths, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, writeVec_apply, block]

theorem product_lengths (z : Point n) :
    ‖∏ i, (lengths z i : ℂ)‖ ≤ tripartiteScale * ‖writeVec z‖^3 := by
  have ha : 0 < tripartiteScale := by linarith [tripartiteScale_ge]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_prod, ← prod_pow,
    mul_pow, tripartiteScale_sq]
  have hh := product_mean (x := fun i => (lengths z i)^2) (fun _ => sq_nonneg _)
  rw [lengths_sq, Fintype.card_fin] at hh
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact hh.trans_eq (by push_cast; ring)

theorem normalize_blocks (hn : 0 < n) (z : Point n) :
    ∃ u : Point n, UnitBlocks u ∧ z = rescale (fun i => (lengths z i : ℂ)) u := by
  let u : Point n := fun p => if lengths z p.1 = 0 then center n p else
    z p / (lengths z p.1 : ℂ)
  have he (i : Fin 3) : ∑ j, ‖z (i,j)‖^2 = (lengths z i)^2 :=
    (EuclideanSpace.norm_sq_eq (writeVec (block z i))).symm
  refine ⟨u,?_,?_⟩
  · intro i
    by_cases h : lengths z i = 0
    · simpa only [u, if_pos h] using unit_center hn i
    simp only [u, if_neg h, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, ← sum_div, he, div_self (pow_ne_zero 2 h)]
  · funext p
    have hzero (h : lengths z p.1 = 0) : z p = 0 := by
      have e : writeVec (block z p.1) = 0 := norm_eq_zero.mp h
      exact congrArg (fun x : Space (Fin n) => x p.2) e
    unfold rescale u
    split
    · rename_i h
      simp only [h, Complex.ofReal_zero, zero_mul, hzero h]
    · rename_i h
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)]

end

end NearTransversals
