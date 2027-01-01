module

public import Mathlib

@[expose] public section

/-! Canonical orientation of alternating cycles, allowing doubled edges. -/

namespace SpectralFactors.Upper

open Finset Real
open scoped Classical

noncomputable section

open Equiv Equiv.Perm

variable {V : Type} [Fintype V]

def orbit (p : Perm V) (x : V) : Finset V := univ.filter (p.SameCycle x)

lemma orbit_step (p : Perm V) (x : V) : orbit p (p x) = orbit p x := by
  ext y
  simp [orbit, sameCycle_apply_left]

lemma orbit_subset (p q : Perm V) (h : ∀ x, q.SameCycle x (p x)) (x : V) :
    orbit p x ⊆ orbit q x := by
  intro y hy
  obtain ⟨n,rfl⟩ := (mem_filter.mp hy).2.exists_nat_pow_eq
  clear hy
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  induction n with
  | zero => rw [pow_zero]; exact SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (h _)

def rank (s : Finset V) := Fintype.equivFin (Finset V) s

/-- Two ordered involutions without fixed points. -/
@[ext] structure Duo (V : Type) where
  f : Perm V
  g : Perm V
  ff : ∀ x, f (f x) = x
  gg : ∀ x, g (g x) = x
  nf : ∀ x, f x ≠ x
  ng : ∀ x, g x ≠ x

namespace Duo

variable (R : Duo V)

def walk := R.f * R.g

lemma walk_apply (x : V) : R.walk x = R.f (R.g x) := rfl

lemma walk_g (x : V) : R.walk (R.g x) = R.f x := by rw [walk_apply,R.gg]

lemma walk_ne (n : ℕ) (x : V) : (R.walk ^ n) x ≠ R.f x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero =>
    rw [pow_zero]
    exact (R.nf x).symm
  | one =>
    rw [pow_one, walk_apply]
    exact R.f.injective.ne (R.ng x)
  | more n ih _ =>
    intro h
    rw [pow_succ', Perm.mul_apply, pow_succ, Perm.mul_apply, ← R.walk_g x] at h
    have hh := R.walk.injective h
    apply ih (R.walk x)
    exact hh.trans (by rw [walk_apply, R.ff])

lemma orbit_ne (x : V) : orbit R.walk x ≠ orbit R.walk (R.f x) := by
  intro h
  have hh : R.f x ∈ orbit R.walk x := by
    rw [h]
    exact mem_filter.mpr ⟨mem_univ _,SameCycle.refl _ _⟩
  obtain ⟨n,hn⟩ := (mem_filter.mp hh).2.exists_nat_pow_eq
  exact R.walk_ne n x hn

lemma orbit_g (x : V) : orbit R.walk (R.g x) = orbit R.walk (R.f x) := by
  rw [← R.walk_g x, orbit_step]

def first (x : V) : Prop := rank (orbit R.walk x) < rank (orbit R.walk (R.f x))

lemma rank_ne (x : V) : rank (orbit R.walk x) ≠ rank (orbit R.walk (R.f x)) :=
  (Fintype.equivFin (Finset V)).injective.ne (R.orbit_ne x)

lemma first_f (x : V) : R.first (R.f x) ↔ ¬ R.first x := by
  unfold first
  rw [R.ff,not_lt]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (R.rank_ne x).symm⟩

lemma first_g (x : V) : R.first (R.g x) ↔ ¬ R.first x := by
  unfold first
  rw [R.orbit_g, ← R.walk_apply, orbit_step, not_lt]
  exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (R.rank_ne x).symm⟩

def orient : Perm V where
  toFun x := if R.first x then R.f x else R.g x
  invFun x := if R.first x then R.g x else R.f x
  left_inv x := by
    by_cases h : R.first x <;> simp [h, R.first_f, R.first_g, R.ff, R.gg]
  right_inv x := by
    by_cases h : R.first x <;> simp [h, R.first_f, R.first_g, R.ff, R.gg]

lemma orient_apply (x : V) :
    R.orient x = if R.first x then R.f x else R.g x := rfl

lemma orient_inv (x : V) :
    R.orient.symm x = if R.first x then R.g x else R.f x := rfl

lemma orient_choices (x : V) : R.orient x = R.f x ∨ R.orient x = R.g x := by
  rw [orient_apply]
  split <;> simp

lemma square_step (x : V) :
    (R.orient ^ 2) x = R.walk x ∨
    (R.walk ((R.orient ^ 2) x) = x ∧ (R.orient ^ 2) (R.walk x) = x) := by
  by_cases h : R.first x
  · right
    simp [sq,Perm.mul_apply,orient_apply,walk_apply,first_f,first_g,h,R.ff,R.gg]
  · left
    simp [sq,Perm.mul_apply,orient_apply,walk_apply,first_g,h]

lemma square_orbit (x : V) : orbit (R.orient ^ 2) x = orbit R.walk x := by
  apply Subset.antisymm
  · apply orbit_subset
    intro y
    rcases R.square_step y with h | h
    · rw [h]
      exact SameCycle.rfl.apply_right
    · rw [← sameCycle_apply_right, h.1]
  · apply orbit_subset
    intro y
    rcases R.square_step y with h | h
    · rw [← h]
      exact SameCycle.rfl.apply_right
    · rw [← sameCycle_apply_right, h.2]

def readFirst (p : Perm V) (x : V) : Prop :=
  rank (orbit (p ^ 2) x) < rank (orbit (p ^ 2) (p x))

lemma readFirst_iff (x : V) : readFirst R.orient x ↔ R.first x := by
  rw [readFirst,R.square_orbit,R.square_orbit,first]
  rcases R.orient_choices x with h | h
  · rw [h]
  · rw [h,R.orbit_g]

lemma recover_f (x : V) :
    (if readFirst R.orient x then R.orient x else R.orient.symm x) = R.f x := by
  by_cases h : R.first x <;> simp [R.readFirst_iff,orient_apply,orient_inv,h]

lemma recover_g (x : V) :
    (if readFirst R.orient x then R.orient.symm x else R.orient x) = R.g x := by
  by_cases h : R.first x <;> simp [R.readFirst_iff,orient_apply,orient_inv,h]

theorem orient_injective : Function.Injective (orient (V := V)) := by
  intro R S h
  apply Duo.ext
  · apply Equiv.ext
    intro x
    rw [← R.recover_f x, ← S.recover_f x, h]
  · apply Equiv.ext
    intro x
    rw [← R.recover_g x, ← S.recover_g x, h]

end Duo

end

end SpectralFactors.Upper
