module

public import NearTransversals.ProjectedWord

@[expose] public section

/-! Extra cancellation and evaluation at the constant axis. -/

namespace NearTransversals.Words

open Finset Moments

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n N : ℕ} {β : ℝ} {d : ι → ℕ}

theorem amplitude_one : Amplitude (fun _ : ι => 1) where
  unit := by simp
  bounded _ := by norm_num

@[simp] theorem absent_one (d : ι → ℕ) : absentProd (fun _ => 1) d = 1 := by
  simp [absentProd]

def mainTerm (d : ι → ℕ) := ∏ i ∈ present d, value 1 (d i)

theorem mainTerm_le (d : ι → ℕ) : ‖mainTerm d‖ ≤ 16^length d := by
  rw [mainTerm, norm_prod]
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => le_add_of_nonneg_left (norm_nonneg (slope 1 (d i))))).trans
    (amplitude_one.product d)

theorem parity_bound (h : SmallScale n N β) (hd : length d ≤ 3*N) :
    ‖projected n (fun _ => 1) d‖ ≤ (24*β^2)^upHalf (singles d).card * 16^length d := by
  rw [projected_present, absent_one, one_mul]
  have hs : singles d ⊆ present d := fun i hi => mem_present.mpr (by rw [mem_singles.mp hi]; decide)
  refine (affine_forced h ((present_le _).trans hd) _ _ hs ?_).trans
    (mul_le_mul_of_nonneg_left (amplitude_one.product d) (by positivity))
  intro i hi
  rw [mem_singles.mp hi, constant_one]

theorem constant_error (h : SmallScale n N β) (hd : length d ≤ 3*N) :
    ‖projected n (fun _ => 1) d - mainTerm d‖ ≤ 24*β^2 * 16^length d := by
  rw [projected_present, absent_one, one_mul, mainTerm]
  exact (affine_error h ((present_le _).trans hd) _ _).trans
    (mul_le_mul_of_nonneg_left (amplitude_one.product d) (by positivity))

theorem mainTerm_zero (hs : (singles d).Nonempty) : mainTerm d = 0 := by
  obtain ⟨i,hi⟩ := hs
  have he := mem_singles.mp hi
  have hp : i ∈ present d := mem_present.mpr (by rw [he]; decide)
  exact prod_eq_zero hp (by rw [he, constant_one])

theorem mainTerm_double (hd : ∀ i ∈ present d, d i = 2) :
    mainTerm d = (-1)^(present d).card := by
  unfold mainTerm
  exact (prod_congr rfl fun i hi => by rw [hd i hi, constant_two]).trans (prod_const _)

theorem projected_empty (n : ℕ) (a : ι → ℂ) :
    projected n a (fun _ => 0) = ∏ i, star (a i) := by
  simp only [projected, factor_zero, ← map_prod]
  rw [← mul_one (Polynomial.C _), average_scalar, average_one, mul_one]
  rw [map_prod]
  rfl

end

end NearTransversals.Words
