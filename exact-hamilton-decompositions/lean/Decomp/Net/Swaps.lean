module

public import Decomp.Circuit

@[expose] public section

/-!
# Products of optional transpositions, transported by injections
-/

namespace Decomp

open Equiv Equiv.Perm

variable {ι κ W W' : Type*} [DecidableEq W] [DecidableEq W']

lemma optSwaps_inj {φ : W → W'} (hφ : Function.Injective φ) (a b : ι → W) (ε : ι → Bool) (l : List ι) (w : W) :
    optSwaps (fun i => φ (a i)) (fun i => φ (b i)) ε l (φ w) = φ (optSwaps a b ε l w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    simp only [optSwaps, Perm.mul_apply]
    split_ifs
    · rw [← hφ.map_swap, ih]
    · simp only [Perm.one_apply, ih]

lemma optSwaps_fix (a b : ι → W) (ε : ι → Bool) (l : List ι) (w : W) (h : ∀ i ∈ l, w ≠ a i ∧ w ≠ b i) : optSwaps a b ε l w = w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [optSwaps, Perm.mul_apply]
    have h1 := h i List.mem_cons_self
    split_ifs
    · rw [swap_apply_of_ne_of_ne h1.1 h1.2, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
    · rw [Perm.one_apply, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

lemma optSwaps_list_map (g : κ → ι) (a b : ι → W) (ε : ι → Bool) (l : List κ) :
    optSwaps a b ε (l.map g) = optSwaps (fun i => a (g i)) (fun i => b (g i)) (fun i => ε (g i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, optSwaps, ih]

/-- Two functions on a finite type with the same values: if one is injective, so is the other one. -/
lemma injective_of_range {A B : Type*} [Finite A] {f g : A → B} (hg : Function.Injective g) (h : ∀ a, ∃ b, f b = g a) : Function.Injective f := by
  choose k hk using h
  have hk1 : Function.Injective k := fun a b h => hg (by rw [← hk, ← hk, h])
  have hk2 := Finite.injective_iff_surjective.1 hk1
  intro x y hxy
  obtain ⟨x, rfl⟩ := hk2 x
  obtain ⟨y, rfl⟩ := hk2 y
  rw [hk, hk] at hxy
  rw [hg hxy]

end Decomp
