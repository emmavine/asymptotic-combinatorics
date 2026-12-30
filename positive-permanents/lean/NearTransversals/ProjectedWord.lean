module

public import NearTransversals.LetterFactors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! A projected test as a function of its letter multiplicities. -/

namespace NearTransversals.Words

open Polynomial Finset Moments
open scoped ComplexConjugate

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def length (d : ι → ℕ) := ∑ x, d x

def present (d : ι → ℕ) := univ.filter (fun x => 0 < d x)

def singles (d : ι → ℕ) := univ.filter (fun x => d x = 1)

def absentProd (a : ι → ℂ) (d : ι → ℕ) := ∏ x ∈ univ \ present d, conj (a x)

def projected (n : ℕ) (a : ι → ℂ) (d : ι → ℕ) := average n (∏ x, factor (a x) (d x))

structure Amplitude (a : ι → ℂ) : Prop where
  unit : ∑ x, ‖a x‖^2 = (Fintype.card ι : ℝ)
  bounded : ∀ x, ‖a x‖ ≤ 2

variable {a : ι → ℂ} {n N : ℕ} {β : ℝ}

@[simp] theorem mem_present {d : ι → ℕ} {i : ι} : i ∈ present d ↔ 0 < d i := by
  simp [present]

@[simp] theorem mem_singles {d : ι → ℕ} {i : ι} : i ∈ singles d ↔ d i = 1 := by
  simp [singles]

theorem sum_present (d : ι → ℕ) : ∑ i ∈ present d, d i = length d := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  exact Nat.eq_zero_of_not_pos (mt mem_present.mpr hi)

theorem present_le (d : ι → ℕ) : (present d).card ≤ length d := by
  rw [← sum_present]
  simpa only [sum_const, smul_eq_mul, mul_one] using sum_le_sum (s := present d)
    (f := fun _ => 1) (g := d) (fun _ hi => mem_present.mp hi)

theorem split_product (a : ι → ℂ) (d : ι → ℕ) :
    ∏ x, factor (a x) (d x) =
      C (absentProd a d) * ∏ x ∈ present d, factor (a x) (d x) := by
  rw [← prod_sdiff (subset_univ (present d)) (f := fun x => factor (a x) (d x)),
    absentProd, map_prod]
  congr 1
  apply prod_congr rfl
  intro i hi
  have he := Nat.eq_zero_of_not_pos (mt mem_present.mpr (mem_sdiff.mp hi).2)
  rw [he, factor_zero]

theorem projected_present (n : ℕ) (a : ι → ℂ) (d : ι → ℕ) :
    projected n a d = absentProd a d *
      average n (∏ i ∈ present d, affine (value (a i) (d i)) (slope (a i) (d i))) := by
  rw [projected, split_product, average_scalar]
  rfl

theorem Amplitude.absent (ha : Amplitude a) (d : ι → ℕ) :
    ‖absentProd a d‖ ≤ 2^length d := by
  let s := univ \ present d
  have he : ∑ i ∈ s, (‖a i‖^2-1) ≤ (length d:ℝ) := by
    have hu : ∑ i ∈ s, ‖a i‖^2 ≤ (Fintype.card ι : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans_eq ha.unit
    have hc : (s.card:ℝ) + (present d).card = Fintype.card ι := by
      exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ (present d))).trans (card_univ)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    linarith [show ((present d).card:ℝ) ≤ length d by exact_mod_cast present_le d]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), absentProd, norm_prod, ← prod_pow]
  calc
    _ ≤ ∏ i ∈ s, Real.exp (‖a i‖^2-1) := by
      refine prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => ?_)
      rw [Complex.norm_conj]
      linarith [Real.add_one_le_exp (‖a i‖^2-1)]
    _ ≤ Real.exp (length d) := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr he
    _ ≤ (2^length d : ℝ)^2 := by
      rw [← Real.exp_one_pow, ← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _

theorem Amplitude.product (ha : Amplitude a) (d : ι → ℕ) :
    ∏ i ∈ present d, (‖slope (a i) (d i)‖ + ‖value (a i) (d i)‖) ≤ 16^length d := by
  refine (prod_le_prod₀ (fun _ _ => by positivity) (fun i hi =>
    norm_total (ha.bounded i) (mem_present.mp hi))).trans_eq ?_
  rw [prod_pow_eq_pow_sum, sum_present]

theorem Amplitude.scaled (ha : Amplitude a) (h : SmallScale n N β) (d : ι → ℕ) :
    ∏ i ∈ present d, (5*β*‖slope (a i) (d i)‖ + ‖value (a i) (d i)‖) ≤
      16^length d * ∏ i ∈ singles d, (β + defect (a i)) := by
  have hp := h.pos
  refine (prod_le_prod₀ (fun _ _ => by positivity) (fun i hi =>
    norm_scaled (ha.bounded i) (mem_present.mp hi) hp.le h.le)).trans_eq ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_present, ← prod_filter]
  have he : (present d).filter (fun i => d i = 1) = singles d := by
    ext i
    simp only [mem_filter, mem_present, mem_singles]
    omega
  rw [he]

theorem Amplitude.proxy (ha : Amplitude a) (h : SmallScale n N β) {d : ι → ℕ}
    (hd : length d ≤ 3*N) :
    ‖projected n a d‖ ≤ 32^length d * ∏ i ∈ singles d, (β + defect (a i)) := by
  rw [projected_present, norm_mul]
  have hu := (affine_geometric h ((present_le d).trans hd) _ _).trans (ha.scaled h d)
  refine (mul_le_mul (ha.absent d) hu (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow]
  norm_num

end

end NearTransversals.Words
