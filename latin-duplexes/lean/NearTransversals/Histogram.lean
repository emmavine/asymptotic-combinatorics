module

public import NearTransversals.ProjectedWord
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Set.Function

@[expose] public section

/-! A partially retained word, with a set of letters available for retention. -/

namespace NearTransversals.Words

open Polynomial Finset Moments
open scoped ComplexConjugate Classical

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

def hist (s : Finset κ) (f : κ → ι) (x : ι) := (s.filter fun i => f i = x).card

@[simp] theorem hist_empty (f : κ → ι) (x : ι) : hist ∅ f x = 0 := by simp [hist]

theorem hist_insert {s : Finset κ} (f : κ → ι) {i : κ} (hi : i ∉ s) (x : ι) :
    hist (insert i s) f x = if f i = x then hist s f x + 1 else hist s f x := by
  rw [hist, filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hi (mem_filter.mp h).1)]
    rfl
  · rfl

theorem hist_length (s : Finset κ) (f : κ → ι) : length (hist s f) = s.card := by
  unfold length hist
  simpa using sum_card_fiberwise_eq_card_filter s univ f

theorem hist_pos {s : Finset κ} {f : κ → ι} {x : ι} :
    0 < hist s f x ↔ x ∈ s.image f := by
  simp [hist, card_pos, Finset.Nonempty]

theorem hist_present (s : Finset κ) (f : κ → ι) : present (hist s f) = s.image f := by
  ext
  rw [mem_present, hist_pos]

theorem factor_succ (a : ℂ) (d : ℕ) :
    factor a (d+1) = C (-a) * factor a d + X * C ((-a)^d) := by
  have he : slope a (d+1) = (-a) * slope a d + (-a)^d := by
    cases d with
    | zero => simp
    | succ d =>
      simp only [slope, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  rw [factor_eq, he, factor_eq, pow_succ, map_add, map_mul, map_mul, map_mul, map_mul]
  ring

def allowedFactor (a : ι → ℂ) (v : Finset ι) (d : ι → ℕ) (x : ι) :=
  if x ∈ v then factor (a x) (d x) else C ((-a x)^(d x))

def allowedProd (a : ι → ℂ) (v : Finset ι) (s : Finset κ) (f : κ → ι) :=
  ∏ x, allowedFactor a v (hist s f) x

theorem allowed_empty (a : ι → ℂ) (v : Finset ι) (f : κ → ι) :
    allowedProd a v ∅ f = C (∏ x ∈ v, conj (a x)) := by
  simp only [allowedProd, allowedFactor, hist_empty, factor_zero, pow_zero, map_one,
    prod_ite_mem_eq, map_prod]

theorem allowed_insert (a : ι → ℂ) (v : Finset ι) (f : κ → ι)
    {s : Finset κ} {i : κ} (hi : i ∉ s) :
    allowedProd a v (insert i s) f =
      C (-a (f i)) * allowedProd a v s f +
      if f i ∈ v then X * allowedProd a (v.erase (f i)) s f else 0 := by
  let R := univ.erase (f i)
  let B := ∏ x ∈ R, allowedFactor a v (hist s f) x
  have he : ∏ x ∈ R, allowedFactor a v (hist (insert i s) f) x = B := by
    refine prod_congr rfl fun x hx => ?_
    have hne := (mem_erase.mp hx).1.symm
    simp only [allowedFactor, hist_insert f hi, if_neg hne]
  have hv : ∏ x ∈ R, allowedFactor a (v.erase (f i)) (hist s f) x = B := by
    refine prod_congr rfl fun x hx => ?_
    have hne : x ≠ f i := (mem_erase.mp hx).1
    by_cases h : x ∈ v
    · simp only [allowedFactor, if_pos h, if_pos (mem_erase.mpr ⟨hne,h⟩)]
    · have hnot : x ∉ v.erase (f i) := fun hx => h (mem_erase.mp hx).2
      simp only [allowedFactor, if_neg hnot, if_neg h]
  unfold allowedProd
  rw [← mul_prod_erase _ _ (mem_univ (f i)), ← mul_prod_erase univ
    (allowedFactor a v (hist s f)) (mem_univ (f i)), ← mul_prod_erase univ
    (allowedFactor a (v.erase (f i)) (hist s f)) (mem_univ (f i)), he, hv]
  rw [show ∏ x ∈ univ.erase (f i), allowedFactor a v (hist s f) x = B from rfl]
  by_cases hh : f i ∈ v
  · simp only [allowedFactor, hh, if_true, hist_insert f hi, mem_erase, ne_eq, not_true,
      false_and, if_false, factor_succ]
    ring
  · simp only [allowedFactor, hh, if_false, hist_insert f hi, if_true, pow_succ, map_mul]
    ring

end

end NearTransversals.Words
