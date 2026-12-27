module

public import HamBip.Block.Count
public import LatinSeq.Theorem

/-!
# The number of the pairs of lists with the same union, and the constant

* `gh_sum_le`: the sum over the profiles, from the bounds for the typical ones;
* `const_id`: the constants of Sections 5 and 6 give exactly `(1 - ρ)^(-1/2) e^(-ρ/2)`, `ρ = 1 / (k-1)²`.
-/

@[expose] public section

namespace HamBip.Block

open Finset Equiv
open LatinSeq (Ik gaussW gaussMain Atypical)
open LatinSeq.SmallBlock (cells Tup GoodM card_Tup_cells gaussW_nonneg Dk limit_le)
open scoped Classical

noncomputable section

variable {n m : ℕ}

theorem gh_eq (π ρ : Fin n → Perm (Fin (2 * m))) :
    ((GH π ρ).card : ℝ) = cellP π ρ (fun g => ((∀ a, RowH a g) ∧ ∀ a, ColH a g) ∧ g ∈ GoodM π ρ) * gaussW π ρ := by
  unfold cellP
  rw [card_Tup_cells]
  rcases (gaussW_nonneg π ρ).eq_or_lt with z | z
  · rw [← z, mul_zero]
    have h : ((GH π ρ).card : ℝ) ≤ Fintype.card (Tup (cells π) (cells ρ)) := by exact_mod_cast card_le_univ _
    rw [card_Tup_cells, ← z] at h
    exact le_antisymm h (Nat.cast_nonneg _)
  · rw [div_mul_cancel₀ _ z.ne']; unfold GH; congr!

theorem gh_le (π ρ : Fin n → Perm (Fin (2 * m))) : ((GH π ρ).card : ℝ) ≤ gaussW π ρ := by
  rw [← card_Tup_cells]; exact_mod_cast card_le_univ _

theorem not_compat {π ρ : Fin n → Perm (Fin (2 * m))} (h : ¬Compat π ρ) : gaussW π ρ = 0 := by
  unfold Compat at h
  push Not at h
  obtain ⟨i, j, h⟩ := h
  exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (if_neg h))

theorem sg_range (π ρ : Fin n → Perm (Fin (2 * m))) : 0 ≤ 1 + (sg π ρ : ℝ) := by
  have h : |sg π ρ| = 1 := by
    unfold sg
    rw [abs_mul, abs_prod, abs_prod, prod_eq_one, prod_eq_one, one_mul]
    · intro v _
      rcases Int.units_eq_one_or (Perm.sign (ρ v)) with h | h <;> rw [h] <;> simp
    · intro v _
      rcases Int.units_eq_one_or (Perm.sign (π v)) with h | h <;> rw [h] <;> simp
  have h2 : -1 ≤ sg π ρ := by have := neg_abs_le (sg π ρ); rw [h] at this; exact this
  have : (-1 : ℝ) ≤ sg π ρ := by exact_mod_cast h2
  linarith

/-- **The sum over the profiles.** -/
theorem gh_sum_le {C Th δ₁ σ δ₂ W : ℝ} (Th0 : 0 ≤ Th) (δ0 : 0 ≤ δ₁)
    (typ : ∀ π ρ : Fin n → Perm (Fin (2 * m)), Typical C π ρ →
      cellP π ρ (fun g => ((∀ a, RowH a g) ∧ ∀ a, ColH a g) ∧ g ∈ GoodM π ρ) ≤ Th * (1 + (sg π ρ : ℝ)) + δ₁)
    (hI : Ik n (2 * m) ≤ (1 + σ) * W)
    (hS : |∑ π : Fin n → Perm (Fin (2 * m)), ∑ ρ : Fin n → Perm (Fin (2 * m)), (sg π ρ : ℝ) * gaussW π ρ| ≤ δ₂ * W)
    (hT : ∑ π : Fin n → Perm (Fin (2 * m)), ∑ ρ : Fin n → Perm (Fin (2 * m)), (if Atypical C π ∨ Atypical C ρ then gaussW π ρ else 0) ≤ δ₂ * W) :
    ∑ π : Fin n → Perm (Fin (2 * m)), ∑ ρ : Fin n → Perm (Fin (2 * m)), ((GH π ρ).card : ℝ) ≤ (Th * (1 + σ + δ₂) + δ₁ * (1 + σ) + δ₂) * W := by
  have each : ∀ π ρ : Fin n → Perm (Fin (2 * m)), ((GH π ρ).card : ℝ) ≤
      (Th * gaussW π ρ + Th * ((sg π ρ : ℝ) * gaussW π ρ)) + δ₁ * gaussW π ρ + (if Atypical C π ∨ Atypical C ρ then gaussW π ρ else 0) := by
    intro π ρ
    have w0 := gaussW_nonneg π ρ
    have a0 : 0 ≤ Th * gaussW π ρ + Th * ((sg π ρ : ℝ) * gaussW π ρ) := by
      have := mul_nonneg (mul_nonneg Th0 (sg_range π ρ)) w0
      linarith
    have a1 : 0 ≤ δ₁ * gaussW π ρ := mul_nonneg δ0 w0
    by_cases h : Atypical C π ∨ Atypical C ρ
    · rw [if_pos h]; linarith [gh_le π ρ]
    · rw [if_neg h, add_zero]
      by_cases c : Compat π ρ
      · rw [not_or] at h
        rw [gh_eq]
        refine (mul_le_mul_of_nonneg_right (typ π ρ ⟨c, h.1, h.2⟩) w0).trans (le_of_eq (by ring))
      · have := gh_le π ρ
        rw [not_compat c] at this ⊢; linarith
  refine (sum_le_sum fun π _ => sum_le_sum fun ρ _ => each π ρ).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have i : ∑ π : Fin n → Perm (Fin (2 * m)), ∑ ρ : Fin n → Perm (Fin (2 * m)), gaussW π ρ = Ik n (2 * m) := rfl
  rw [i]
  have b1 := mul_le_mul_of_nonneg_left hI Th0
  have b2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hS) Th0
  have b3 := mul_le_mul_of_nonneg_left hI δ0
  linarith

/-! ## The constant -/

/-- `exp (-k² (k-2)² / (2 (k-1)²))`. -/
def E0 (m : ℕ) : ℝ := Real.exp (-((2 * m : ℝ) ^ 2 * (2 * m - 2) ^ 2 / (2 * (2 * m - 1) ^ 2)))

/-- `1 - 1 / (k-1)²`. -/
def bb (m : ℕ) : ℝ := 1 - 1 / ((2 * m : ℝ) - 1) ^ 2

theorem bb_bounds (hm : 2 ≤ m) : 8 / 9 ≤ bb m ∧ bb m ≤ 1 := by
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold bb
  have h : 1 / ((2 * m : ℝ) - 1) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h0 : 0 ≤ 1 / ((2 * m : ℝ) - 1) ^ 2 := by positivity
  constructor <;> linarith

/-- **The constant.** -/
theorem const_id (hn : 1 ≤ n) (hm : 2 ≤ m) :
    Dk (2 * m) * Real.exp (-((((2 * m : ℕ) : ℝ) - 1) ^ 2 / 2)) * (E0 m * (rowPH n (2 * m) ^ (2 * m)) * (bb m ^ (2 * m ^ 2))⁻¹) =
      bb m ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / (2 * ((2 * m : ℝ) - 1) ^ 2))) * (Real.exp (-((2 * m : ℝ) ^ 2 - 2 * (2 * m))) / (n : ℝ) ^ (2 * m)) := by
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have b0 : 0 < bb m := by linarith [(bb_bounds hm).1]
  have x0 : (2 * m : ℝ) - 1 ≠ 0 := by linarith
  have ck : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
  have r : rowPH n (2 * m) = 1 / n * bb m ^ (2 * m - 1) := by unfold rowPH bb; rw [ck]
  have d : Dk (2 * m) = bb m ^ (-(((2 * m : ℝ) - 1) ^ 2 / 2)) := by unfold Dk bb; rw [ck]
  have cm : ((2 * m - 1 : ℕ) : ℝ) = 2 * m - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  -- the powers of `b`
  have pw : bb m ^ (-(((2 * m : ℝ) - 1) ^ 2 / 2)) * (bb m ^ (2 * m - 1)) ^ (2 * m) * (bb m ^ (2 * m ^ 2))⁻¹ = bb m ^ (-(1 / 2) : ℝ) := by
    rw [← pow_mul, ← Real.rpow_natCast (bb m) ((2 * m - 1) * (2 * m)), ← Real.rpow_natCast (bb m) (2 * m ^ 2), ← Real.rpow_neg b0.le, ← Real.rpow_add b0,
      ← Real.rpow_add b0]
    congr 1
    rw [Nat.cast_mul, cm]; push_cast; ring
  -- the exponentials
  have ex : Real.exp (-((((2 * m : ℕ) : ℝ) - 1) ^ 2 / 2)) * E0 m =
      Real.exp (-(1 / (2 * ((2 * m : ℝ) - 1) ^ 2))) * Real.exp (-((2 * m : ℝ) ^ 2 - 2 * (2 * m))) := by
    unfold E0
    rw [← Real.exp_add, ← Real.exp_add, ck]
    congr 1; field_simp; ring
  rw [r, d, mul_pow, one_div_pow]
  calc _ = (Real.exp (-((((2 * m : ℕ) : ℝ) - 1) ^ 2 / 2)) * E0 m) * (bb m ^ (-(((2 * m : ℝ) - 1) ^ 2 / 2)) * (bb m ^ (2 * m - 1)) ^ (2 * m) * (bb m ^ (2 * m ^ 2))⁻¹) *
        (1 / (n : ℝ) ^ (2 * m)) := by ring
    _ = _ := by rw [pw, ex]; ring

/-- The constant is close to `1`. -/
theorem const_le (hm : 2 ≤ m) {σ : ℝ} (hσ : 1 / ((2 * m : ℝ) - 1) ^ 2 ≤ σ) :
    bb m ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / (2 * ((2 * m : ℝ) - 1) ^ 2))) ≤ 1 + 2 * σ := by
  obtain ⟨b1, b2⟩ := bb_bounds hm
  have b0 : 0 < bb m := by linarith
  have h1 : bb m ^ (-(1 / 2) : ℝ) ≤ bb m ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge b0 b2 (by norm_num)
  have h2 : bb m ^ (-1 : ℝ) ≤ 1 + 2 * σ := by
    rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀ b0]
    have e : 1 / ((2 * m : ℝ) - 1) ^ 2 = 1 - bb m := by unfold bb; ring
    rw [e] at hσ
    nlinarith
  have h3 : Real.exp (-(1 / (2 * ((2 * m : ℝ) - 1) ^ 2))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ 1 / (2 * ((2 * m : ℝ) - 1) ^ 2) := by positivity
    linarith)
  have p0 : 0 ≤ bb m ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg b0.le _
  exact (mul_le_of_le_one_right p0 h3).trans (h1.trans h2)

/-- `D_k ≤ e²`. -/
theorem Dk_le (hm : 2 ≤ m) : Dk (2 * m) ≤ Real.exp 2 := by
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h := limit_le (k := 2 * m) (by omega)
  have h2 : 1 / (2 * (((2 * m : ℕ) : ℝ) - 2)) ≤ 1 := by
    push_cast
    rw [div_le_one (by linarith)]; linarith
  have h3 := h.trans (Real.exp_le_exp.2 h2)
  have e : Dk (2 * m) = Real.exp (1 / 2) * (Real.exp (-(1 / 2)) * Dk (2 * m)) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [e]
  calc _ ≤ Real.exp (1 / 2) * Real.exp 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = Real.exp (3 / 2) := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.2 (by norm_num)

end

end HamBip.Block
