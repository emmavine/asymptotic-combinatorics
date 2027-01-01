module

public import BlockLaws.Model.Scale
public import BlockLaws.Exposure.Average
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace BlockLaws.Model

open Finset

variable {n D i j k : ℕ}

noncomputable section


variable {s v : Sizes i} {a b : Colour i}

def Profile (n : ℕ) (p : Colour i → ℝ) (v : Sizes i) : ℝ :=
  ∑ X ∈ assignments n v, iid p X

def move (v : Sizes i) (a b : Colour i) : Sizes i :=
  fun c => (v c - (if a = c then 1 else 0)) + if b = c then 1 else 0

@[simp] theorem mem_assignments {X : Paint n i} : X ∈ assignments n v ↔ Fits v X := by
  simp [assignments]

theorem count_move (X : Paint n i) (z : Fin n) (b c : Colour i) :
    countColour (Function.update X z b) c + (if X z = c then 1 else 0) =
      countColour X c + (if b = c then 1 else 0) := by
  unfold countColour
  simp only [card_filter]
  rw [← sum_erase_add _ _ (mem_univ z),
    ← sum_erase_add _ (fun j => if X j = c then 1 else 0) (mem_univ z)]
  have he : (∑ j ∈ univ.erase z, if Function.update X z b j = c then 1 else 0) =
      ∑ j ∈ univ.erase z, if X j = c then 1 else 0 := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he, Function.update_self, add_right_comm]

theorem update_fits {X : Paint n i} {z : Fin n} (hx : Fits v X) (hz : X z = a)
    (ha : 0 < v a) : Fits (move v a b) (Function.update X z b) := by
  funext c
  have hc := count_move X z b c
  rw [hz, show countColour X = v from hx] at hc
  unfold move
  by_cases h : a = c
  · subst c
    simp only [if_true] at hc ⊢
    omega
  · simp only [if_neg h] at hc ⊢
    omega

theorem reverse_move (ha : 0 < v a) : move (move v a b) b a = v := by
  funext c
  unfold move
  by_cases h : a = c
  · subst c
    simp
    omega
  · simp [h]

theorem count_b (hab : a ≠ b) : move v a b b = v b + 1 := by simp [move,hab]

theorem single_site (p : Colour i → ℝ) (ha : 0 < v a) (hab : a ≠ b) (z : Fin n) :
    (∑ X ∈ assignments n v with X z = a, iid p X * p b) =
    ∑ X ∈ assignments n (move v a b) with X z = b, iid p X * p a := by
  refine sum_bij' (fun X _ => Function.update X z b) (fun X _ => Function.update X z a) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨hv,hz⟩ := mem_filter.mp hX
    rw [mem_filter, mem_assignments, Function.update_self]
    exact ⟨update_fits (mem_assignments.mp hv) hz ha, rfl⟩
  · intro X hX
    obtain ⟨hv,hz⟩ := mem_filter.mp hX
    have hu := update_fits (b := a) (mem_assignments.mp hv) hz (by rw [count_b hab]; omega)
    rw [reverse_move ha] at hu
    simpa using hu
  · intro X hX
    rw [Function.update_idem, ← (mem_filter.mp hX).2, Function.update_eq_self]
  · intro X hX
    rw [Function.update_idem, ← (mem_filter.mp hX).2, Function.update_eq_self]
  · intro X hX
    rw [← (mem_filter.mp hX).2]
    exact (Exposure.swap_weight (p := p) z X b).symm

theorem sum_sites (n : ℕ) (p : Colour i → ℝ) (v : Sizes i) (a b : Colour i) :
    (∑ z : Fin n, ∑ X ∈ assignments n v with X z = a, iid p X * p b) =
      Profile n p v * v a * p b := by
  simp only [sum_filter]
  rw [sum_comm]
  unfold Profile
  rw [sum_mul, sum_mul]
  refine sum_congr rfl ?_
  intro X hx
  have h : countColour X = v := mem_assignments.mp hx
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← show countColour X a = v a by rw [h]]
  unfold countColour
  ring

theorem balance (p : Colour i → ℝ) (ha : 0 < v a) (hab : a ≠ b) :
    Profile n p v * v a * p b = Profile n p (move v a b) * (v b + 1 : ℝ) * p a := by
  have h := sum_congr (s₁ := univ) rfl (fun z (_ : z ∈ (univ : Finset (Fin n))) =>
    single_site p ha hab z)
  rwa [sum_sites, sum_sites, count_b hab, Nat.cast_add, Nat.cast_one] at h


end
end BlockLaws.Model
