module

public import SteinerMaxima.Shift.Basic

@[expose] public section

/-! Commuting words of shifts preserve the fresh-letter identity. -/

namespace SteinerMaxima

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Shift

variable {n : ℕ}

variable {u : Phase n} {F G : Field n} {H S : Site n}

theorem fresh_zero (u : Phase n) : Fresh u 0 := by
  intro H S y hy hs
  simp

theorem Fresh.add (hf : Fresh u F) (hg : Fresh u G) : Fresh u (F+G) := by
  intro H S x hx hy
  simp only [Pi.add_apply, hf H S x hx hy, hg H S x hx hy]
  ring

theorem fresh_sum {ι : Type*} (s : Finset ι) (f : ι → Field n)
    (h : ∀ i ∈ s, Fresh u (f i)) : Fresh u (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fresh_zero u
  | @insert x s hx ih =>
    rw [sum_insert hx]
    exact (h x (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

def act (op : Fin n → Module.End ℂ (Field n)) (l : List (Fin n)) :
    Module.End ℂ (Field n) := (l.map op).prod

@[simp] lemma act_nil (op : Fin n → Module.End ℂ (Field n)) : act op [] = 1 := rfl
@[simp] lemma act_cons (op : Fin n → Module.End ℂ (Field n)) (x : Fin n)
    (l : List (Fin n)) : act op (x :: l) = op x * act op l := rfl

theorem Fresh.word (hf : Fresh u F) (l : List (Fin n)) : Fresh u (act (D u) l F) := by
  induction l with
  | nil => exact hf
  | cons x l ih => exact ih.diff x

theorem Fresh.wordN (hf : Fresh u F) (l : List (Fin n)) : Fresh u (act N l F) := by
  induction l with
  | nil => exact hf
  | cons x l ih => exact ih.step x

def free (u : Phase n) (H : Site n) : ℂ := ∏ x ∈ Hᶜ, conj (u x)

def initial (u : Phase n) : Field n := fun H S => if S = ∅ then free u H else 0

theorem fresh_initial (u : Phase n) : Fresh u (initial u) := by
  intro H S x hx hs
  by_cases he : S = ∅
  · have hset : (insert x H)ᶜ = (Hᶜ).erase x := by
      ext y
      simp [and_comm,not_or]
    simp only [initial,he,if_true,insert_ne_empty,if_false,add_zero,free,hset]
    exact (mul_prod_erase _ _ (mem_compl.mpr hx)).symm
  · simp [initial,he]

end Shift

end

end SteinerMaxima
