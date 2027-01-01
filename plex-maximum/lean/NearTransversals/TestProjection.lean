module

public import NearTransversals.Orthogonal
public import NearTransversals.DegreeBound

@[expose] public section

/-! The square-free test after projection in a single block. -/

namespace NearTransversals

open Contour Finset Real

noncomputable section

variable {n : ℕ}

def blockTest (x : Fin n → ℂ) : ℂ := ∏ i, (Real.sqrt n : ℂ) * x i

def selection (x y : Fin n → ℂ) (S : Finset (Fin n)) : ℂ :=
  ∏ i, (Real.sqrt n : ℂ) * (if i ∈ S then x i else y i)

def low (x y : Fin n → ℂ) (l : ℕ) :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset with S.card ≤ l, selection x y S

theorem selection_eq (x y : Fin n → ℂ) (S : Finset (Fin n)) :
    selection x y S = (∏ i ∈ S, (Real.sqrt n : ℂ) * x i) *
      ∏ i ∈ univ \ S, (Real.sqrt n : ℂ) * y i := by
  have he := prod_piecewise univ S (fun i => (Real.sqrt n : ℂ) * x i)
    (fun i => (Real.sqrt n : ℂ) * y i)
  simpa only [piecewise, univ_inter, selection, mul_ite] using he

theorem selection_scale (x y : Fin n → ℂ) (S : Finset (Fin n)) (a b : ℂ) :
    selection (a • x) (b • y) S = a^S.card * b^(n-S.card) * selection x y S := by
  have hl (z : Fin n → ℂ) (t : Finset (Fin n)) (c : ℂ) :
      ∏ i ∈ t, (Real.sqrt n : ℂ) * (c • z) i =
        c^t.card * ∏ i ∈ t, (Real.sqrt n : ℂ) * z i := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [selection_eq, selection_eq, hl, hl, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin]
  ring

theorem selection_sum (x y : Fin n → ℂ) :
    blockTest (x+y) = ∑ S ∈ (univ : Finset (Fin n)).powerset, selection x y S := by
  simp only [blockTest, Pi.add_apply, mul_add, selection_eq, Finset.prod_add]

theorem selection_left (x y : Fin n → ℂ) (a : ℂ) :
    ∑ S ∈ (univ : Finset (Fin n)).powerset, a^S.card * selection x y S =
      blockTest (a • x + y) := by
  rw [selection_sum]
  exact sum_congr rfl fun S _ => by simpa using (selection_scale x y S a 1).symm

theorem selection_right (x y : Fin n → ℂ) (a : ℂ) :
    ∑ S ∈ (univ : Finset (Fin n)).powerset, a^(n-S.card) * selection x y S =
      blockTest (x + a • y) := by
  rw [selection_sum]
  exact sum_congr rfl fun S _ => by simpa using (selection_scale x y S 1 a).symm

theorem blockTest_bound (x : Fin n → ℂ) :
    ‖blockTest x‖ ≤ exp (n * (energy x-1) / 2) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (exp_pos _).le, blockTest, norm_prod, ← prod_pow]
  calc
    _ ≤ ∏ i, exp (n * ‖x i‖^2 - 1) := by
      apply prod_le_prod₀ (fun i _ => sq_nonneg _)
      intro i _
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith [add_one_le_exp (n * ‖x i‖^2 - 1)]
    _ = _ := by
      rw [← exp_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, pow_two, ← exp_add]
      unfold energy
      congr 1
      ring

theorem blockTest_unit {x : Fin n → ℂ} (hx : energy x = 1) : ‖blockTest x‖ ≤ 1 := by
  simpa [hx] using blockTest_bound x

theorem sector_low (α : ℝ) (u z : Point n) :
    sector α u z = ∏ i, low (perp u z i) (parallelPart u z i) ⌊α*n⌋₊ := rfl

theorem test_blocks (z : Point n) : test z = ∏ i, blockTest (block z i) := rfl

variable {x y : Fin n → ℂ}

theorem low_bound (ho : herm x y = 0) (he : energy x + energy y = 1) (l : ℕ) :
    ‖low x y l‖ ≤ n+1 := by
  have hu (z : ℂ) (hz : ‖z‖ = exp 0) :
      ‖∑ S ∈ (univ : Finset (Fin n)).powerset, z^S.card * selection x y S‖ ≤ 1 := by
    rw [selection_left]
    apply blockTest_unit
    have hh := energy_orth_scaled ho z 1
    simpa [hz, he] using hh
  have hb := degrees_bound (n := n) (fun j => j ≤ l) (d := Finset.card)
    (fun S _ => by simpa using S.card_le_univ) zero_le_one hu
    (q := 0) (fun _ _ _ => by simp)
  simpa only [low, neg_zero, exp_zero, one_mul, mul_one] using hb

theorem blockTest_stretched (ho : herm x y = 0) (he : energy x + energy y = 1)
    (z : ℂ) (hz : ‖z‖ = exp 1) :
    ‖blockTest (z • x + y)‖ ≤ exp (4*n*energy x) := by
  have hh := energy_orth_scaled ho z 1
  simp only [one_smul, norm_one, one_pow, one_mul, hz] at hh
  refine (blockTest_bound _).trans (exp_le_exp.mpr ?_)
  rw [hh]
  have hs : exp 1 ^ 2 ≤ 9 := by nlinarith [exp_one_lt_three, exp_pos 1]
  have ht := mul_le_mul_of_nonneg_right hs (energy_nonneg x)
  have he' : exp 1^2 * energy x + energy y - 1 ≤ 8 * energy x := by linarith
  linarith only [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) n)]

end

end NearTransversals
