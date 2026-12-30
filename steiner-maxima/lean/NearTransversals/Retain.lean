module

public import NearTransversals.Histogram

@[expose] public section

/-!
# Exact projection formula for arbitrary words

Induction on positions with a variable set of available letters
separates keeping a position from returning it to the axis.
-/

namespace NearTransversals.Words

open Polynomial Finset Moments
open scoped ComplexConjugate Classical

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

def valid (v : Finset ι) (f : κ → ι) (t : Finset κ) :=
  Set.InjOn f t ∧ t.image f ⊆ v

def keep (a : ι → ℂ) (v : Finset ι) (s : Finset κ) (f : κ → ι) (t : Finset κ) : ℂ[X] :=
  if valid v f t then
    C ((∏ j ∈ s \ t, -a (f j)) * ∏ x ∈ v \ t.image f, conj (a x)) * X^t.card
  else 0

variable {s t : Finset κ} {i : κ}

theorem valid_insert (v : Finset ι) (f : κ → ι) (hi : i ∉ t) :
    valid v f (insert i t) ↔ f i ∈ v ∧ valid (v.erase (f i)) f t := by
  rw [valid, coe_insert, Set.injOn_insert (show i ∉ (t : Set κ) from hi), image_insert,
    insert_subset_iff, valid, subset_erase, ← coe_image, mem_coe]
  tauto

theorem keep_skip (a : ι → ℂ) (v : Finset ι) (f : κ → ι) (hi : i ∉ s) (ht : t ⊆ s) :
    keep a v (insert i s) f t = C (-a (f i)) * keep a v s f t := by
  have he : i ∉ t := fun h => hi (ht h)
  simp only [keep, insert_sdiff_of_notMem _ he,
    prod_insert (show i ∉ s \ t from fun h => hi (mem_sdiff.mp h).1), map_mul]
  split <;> ring

theorem keep_add (a : ι → ℂ) (v : Finset ι) (f : κ → ι) (hi : i ∉ s) (ht : t ⊆ s) :
    keep a v (insert i s) f (insert i t) =
      if f i ∈ v then X * keep a (v.erase (f i)) s f t else 0 := by
  have he : i ∉ t := fun h => hi (ht h)
  have hv : v \ insert (f i) (t.image f) = v.erase (f i) \ t.image f := by
    ext x
    simp [and_assoc, and_left_comm, and_comm]
  simp only [keep, valid_insert v f he, insert_sdiff_insert, sdiff_insert_of_notMem hi,
    image_insert, hv, card_insert_of_notMem he, pow_succ]
  by_cases hh : f i ∈ v
  · simp only [if_pos hh, and_iff_right hh]
    split <;> ring
  · simp [hh]

theorem allowed_expansion (a : ι → ℂ) (v : Finset ι) (s : Finset κ) (f : κ → ι) :
    allowedProd a v s f = ∑ t ∈ s.powerset, keep a v s f t := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp [allowed_empty, keep, valid]
  | @insert i s hi ih =>
    rw [allowed_insert a v f hi, sum_powerset_insert hi, ih, ih, mul_sum]
    congr 1
    · exact sum_congr rfl fun t ht => (keep_skip a v f hi (mem_powerset.mp ht)).symm
    rw [sum_congr rfl (fun t ht => keep_add a v f hi (mem_powerset.mp ht))]
    split <;> rename_i hh <;> simp [hh, mul_sum]

theorem projected_formula (n : ℕ) (a : ι → ℂ) (s : Finset κ) (f : κ → ι) :
    projected n a (hist s f) =
      ∑ t ∈ s.powerset, if Set.InjOn f (t : Set κ) then
        weight n t.card * (∏ j ∈ s \ t, -a (f j)) *
          ∏ x ∈ univ \ t.image f, conj (a x)
      else 0 := by
  have he : ∏ x, factor (a x) (hist s f x) = allowedProd a univ s f := by
    simp [allowedProd, allowedFactor]
  rw [projected, he, allowed_expansion, map_sum]
  apply sum_congr rfl
  intro t _
  by_cases ht : Set.InjOn f (t : Set κ)
  · rw [keep, if_pos (show valid univ f t from ⟨ht,subset_univ _⟩),
      average_monomial, if_pos ht, mul_assoc]
  · simp [keep, valid, ht]

end

end NearTransversals.Words
