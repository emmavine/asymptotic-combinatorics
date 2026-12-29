module

public import Mathlib
public import Decomp.Circuit

@[expose] public section

/-!
# The two factorizations of `H(5,2)` behind the commutator

The two sides of `H(5,2)` are both numbered by the ten pairs of `{0,…,4}` in lexicographic order, the right side after
complementation; a left number and a right number are joined when the pairs are disjoint. `F` and `G` are two
factorizations in three perfect matchings, the colours `0, 1, 2`. The main colour is `1`.

The *wires* of a colour enter a copy of `H(5,2)` through a numbering `ell c s k : wire → left number` where `s` is the
command and `k` the copy (three copies for each command). Seen on the wires, replacing `F` by `G` in the three copies of
the command `s` acts on the main colour as the transposition `(0 s+1)` and does nothing on the two other colours.
-/

namespace Decomp.Commutator

open Equiv Equiv.Perm

/-- The ten pairs of `{0,…,4}` in lexicographic order. -/
def pair : Fin 10 → Finset (Fin 5) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

/-- The reference factorization. -/
def F : Fin 3 → Perm (Fin 10) := ![
  ⟨![7, 5, 6, 4, 9, 8, 1, 3, 2, 0], ![9, 6, 8, 7, 3, 1, 2, 0, 5, 4], by decide, by decide⟩,
  ⟨![8, 9, 4, 5, 2, 3, 7, 6, 0, 1], ![8, 9, 4, 5, 2, 3, 7, 6, 0, 1], by decide, by decide⟩,
  ⟨![9, 6, 8, 7, 3, 1, 2, 0, 5, 4], ![7, 5, 6, 4, 9, 8, 1, 3, 2, 0], by decide, by decide⟩]

/-- The second factorization. -/
def G : Fin 3 → Perm (Fin 10) := ![
  ⟨![7, 5, 6, 4, 9, 8, 2, 3, 0, 1], ![8, 9, 6, 7, 3, 1, 2, 0, 5, 4], by decide, by decide⟩,
  ⟨![8, 9, 4, 5, 3, 1, 7, 6, 2, 0], ![9, 5, 8, 4, 2, 3, 7, 6, 0, 1], by decide, by decide⟩,
  ⟨![9, 6, 8, 7, 2, 3, 1, 0, 5, 4], ![7, 6, 4, 5, 9, 8, 1, 3, 2, 0], by decide, by decide⟩]

/-- `F` and `G` are factorizations of `H(5,2)`: the three colours cover each edge exactly once. -/
theorem factorization : ∀ i j, (∃! c, F c i = j) ↔ Disjoint (pair i) (pair j) := by
  simp only [ExistsUnique]
  decide +kernel

theorem factorization_F : ∀ i j, Disjoint (pair i) (pair j) ↔ ∃ c, F c i = j := by decide +kernel

theorem factorization_G : ∀ i j, Disjoint (pair i) (pair j) ↔ ∃ c, G c i = j := by decide +kernel

theorem F_injective : ∀ i c c', F c i = F c' i → c = c' := by decide +kernel

theorem G_injective : ∀ i c c', G c i = G c' i → c = c' := by decide +kernel

/-- Numbering of the wires of the main colour at the first two copies of the command `s`. -/
def ellMain : Fin 9 → Perm (Fin 10) := ![
  ⟨![4, 5, 9, 8, 0, 1, 2, 3, 6, 7], ![4, 5, 6, 7, 0, 1, 8, 9, 3, 2], by decide, by decide⟩,
  ⟨![4, 9, 5, 8, 0, 1, 2, 3, 6, 7], ![4, 5, 6, 7, 0, 2, 8, 9, 3, 1], by decide, by decide⟩,
  ⟨![4, 9, 8, 5, 0, 1, 2, 3, 6, 7], ![4, 5, 6, 7, 0, 3, 8, 9, 2, 1], by decide, by decide⟩,
  ⟨![4, 9, 8, 0, 5, 1, 2, 3, 6, 7], ![3, 5, 6, 7, 0, 4, 8, 9, 2, 1], by decide, by decide⟩,
  ⟨![4, 9, 8, 0, 1, 5, 2, 3, 6, 7], ![3, 4, 6, 7, 0, 5, 8, 9, 2, 1], by decide, by decide⟩,
  ⟨![4, 9, 8, 0, 1, 2, 5, 3, 6, 7], ![3, 4, 5, 7, 0, 6, 8, 9, 2, 1], by decide, by decide⟩,
  ⟨![4, 9, 8, 0, 1, 2, 3, 5, 6, 7], ![3, 4, 5, 6, 0, 7, 8, 9, 2, 1], by decide, by decide⟩,
  ⟨![4, 9, 8, 0, 1, 2, 3, 6, 5, 7], ![3, 4, 5, 6, 0, 8, 7, 9, 2, 1], by decide, by decide⟩,
  ⟨![4, 9, 8, 0, 1, 2, 3, 6, 7, 5], ![3, 4, 5, 6, 0, 9, 7, 8, 2, 1], by decide, by decide⟩]

/-- Numbering of the wires of the main colour at the third copy of the command `s`. -/
def ellMain' : Fin 9 → Perm (Fin 10) := ![
  ⟨![4, 9, 5, 8, 0, 1, 2, 3, 6, 7], ![4, 5, 6, 7, 0, 2, 8, 9, 3, 1], by decide, by decide⟩,
  ⟨![4, 5, 9, 8, 0, 1, 2, 3, 6, 7], ![4, 5, 6, 7, 0, 1, 8, 9, 3, 2], by decide, by decide⟩,
  ⟨![4, 5, 8, 9, 0, 1, 2, 3, 6, 7], ![4, 5, 6, 7, 0, 1, 8, 9, 2, 3], by decide, by decide⟩,
  ⟨![4, 5, 8, 0, 9, 1, 2, 3, 6, 7], ![3, 5, 6, 7, 0, 1, 8, 9, 2, 4], by decide, by decide⟩,
  ⟨![4, 5, 8, 0, 1, 9, 2, 3, 6, 7], ![3, 4, 6, 7, 0, 1, 8, 9, 2, 5], by decide, by decide⟩,
  ⟨![4, 5, 8, 0, 1, 2, 9, 3, 6, 7], ![3, 4, 5, 7, 0, 1, 8, 9, 2, 6], by decide, by decide⟩,
  ⟨![4, 5, 8, 0, 1, 2, 3, 9, 6, 7], ![3, 4, 5, 6, 0, 1, 8, 9, 2, 7], by decide, by decide⟩,
  ⟨![4, 5, 8, 0, 1, 2, 3, 6, 9, 7], ![3, 4, 5, 6, 0, 1, 7, 9, 2, 8], by decide, by decide⟩,
  ⟨![4, 5, 8, 0, 1, 2, 3, 6, 7, 9], ![3, 4, 5, 6, 0, 1, 7, 8, 2, 9], by decide, by decide⟩]

/-- Numbering of the wires of the colour `c` at the copy `k` of the command `s`. -/
def ell (c : Fin 3) (s : Fin 9) (k : Fin 3) : Perm (Fin 10) :=
  if c = 0 then ⟨![6, 8, 9, 0, 1, 2, 3, 4, 5, 7], ![3, 4, 5, 6, 7, 8, 0, 9, 1, 2], by decide, by decide⟩
  else if c = 1 then (if k = 2 then ellMain' s else ellMain s)
  else ⟨![4, 6, 5, 0, 1, 2, 3, 7, 8, 9], ![3, 4, 5, 6, 0, 2, 1, 7, 8, 9], by decide, by decide⟩

/-- The action on the wires of the colour `c` of the change from `F` to `G` in one copy. -/
def rel (c : Fin 3) (s : Fin 9) (k : Fin 3) : Perm (Fin 10) := (ell c s k)⁻¹ * (F c)⁻¹ * G c * ell c s k

/-- With the setting `G`, the wire `w` reaches the right vertex which is the reference exit of the wire `rel c s k w`. -/
lemma F_ell_rel (c : Fin 3) (s : Fin 9) (k : Fin 3) (w : Fin 10) :
    F c (ell c s k (rel c s k w)) = G c (ell c s k w) := by simp [rel]

/-- **The commutator.** On the main colour the three copies of the command `s` act as the transposition `(0 s+1)`. -/
theorem rel_main : ∀ s, rel 1 s 2 * rel 1 s 1 * rel 1 s 0 = swap 0 s.succ := by decide +kernel

/-- The two other colours receive the cube of a three-cycle. -/
theorem rel_aux : ∀ s, rel 0 s 2 * rel 0 s 1 * rel 0 s 0 = 1 ∧ rel 2 s 2 * rel 2 s 1 * rel 2 s 0 = 1 := by
  decide +kernel

/-- The colours `0` and `1` of `F` form a Hamilton cycle of `H(5,2)`. -/
theorem F_zero_one : (F 0)⁻¹ * F 1 = List.formPerm [0, 5, 7, 2, 3, 1, 4, 8, 9, 6] := by decide +kernel

end Decomp.Commutator
