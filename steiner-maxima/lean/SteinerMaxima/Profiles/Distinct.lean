module

public import SteinerMaxima.Profiles.Input

@[expose] public section

/-! Exact products without replacement in the two short tails. -/

namespace SteinerMaxima.Profiles

open Finset SteinerMatchings SteinerMatchings.Laws
open scoped BigOperators Classical ComplexConjugate Real

noncomputable section

variable {n r : ℕ}

open Function

def noRepeat (S : Finset (Fin n)) (s : Fin n → ℂ) (r : ℕ) : ℂ :=
  ∑ y : Word r n, if Injective y ∧ ∀ j, y j ∈ S then ∏ j, s (y j) else 0

theorem cons_in (S : Finset (Fin n)) (i : Fin n) (y : Word r n) :
    (Injective (Laws.cons i y) ∧ ∀ j, Laws.cons i y j ∈ S) ↔
      i ∈ S ∧ Injective y ∧ ∀ j, y j ∈ S.erase i := by
  have hh : Injective (Laws.cons i y) ↔ i ∉ Set.range y ∧ Injective y :=
    Fin.cons_injective_iff
  rw [hh]
  constructor
  · rintro ⟨⟨hi,hy⟩,h⟩
    exact ⟨h 0,hy,fun j => mem_erase.mpr ⟨fun he => hi ⟨j,he⟩, by simpa using h j.succ⟩⟩
  · rintro ⟨hi,hy,h⟩
    refine ⟨⟨?_,hy⟩,?_⟩
    · rintro ⟨j,hj⟩
      exact (mem_erase.mp (h j)).1 hj
    · intro j
      cases j using Fin.cases with
      | zero => exact hi
      | succ j => simpa only [cons_succ] using (mem_erase.mp (h j)).2

theorem noRepeat_succ (S : Finset (Fin n)) (s : Fin n → ℂ) (r : ℕ) :
    noRepeat S s (r+1) = ∑ i ∈ S, s i * noRepeat (S.erase i) s r := by
  rw [noRepeat,Laws.sum_cons]
  refine Eq.trans (sum_subset (subset_univ S) ?_).symm ?_
  · intro i _ hi
    simp [cons_in,hi]
  · apply sum_congr rfl
    intro i hi
    rw [noRepeat,mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [cons_in,hi,true_and,Fin.prod_univ_succ,cons_zero,cons_succ,mul_ite,mul_zero]

theorem noRepeat_one (S : Finset (Fin n)) (s : Fin n → ℂ) :
    noRepeat S s 1 = ∑ i ∈ S, s i := by
  rw [noRepeat_succ]
  apply sum_congr rfl
  intro i _
  have hx (y : Word 0 n) : Injective y := Function.injective_of_subsingleton _
  simp [noRepeat,hx]

theorem noRepeat_two (S : Finset (Fin n)) (s : Fin n → ℂ) :
    noRepeat S s 2 = (∑ i ∈ S, s i)^2 - ∑ i ∈ S, s i^2 := by
  rw [noRepeat_succ,sq,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [noRepeat_one,sum_erase_eq_sub hi]
  ring

theorem noRepeat_three (S : Finset (Fin n)) (s : Fin n → ℂ) :
    noRepeat S s 3 =
      (∑ i ∈ S, s i)^3 - 3*(∑ i ∈ S, s i)*(∑ i ∈ S, s i^2) + 2*(∑ i ∈ S, s i^3) := by
  rw [noRepeat_succ]
  calc
    _ = ∑ i ∈ S, (s i * (∑ j ∈ S, s j)^2 - 2*s i^2*(∑ j ∈ S, s j) -
        s i * (∑ j ∈ S, s j^2) + 2*s i^3) := by
      apply sum_congr rfl
      intro i hi
      rw [noRepeat_two,sum_erase_eq_sub hi,sum_erase_eq_sub hi]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,
        ← sum_mul,← mul_sum,← mul_sum]
      ring

end

end SteinerMaxima.Profiles
