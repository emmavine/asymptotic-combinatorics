module

public import PermutationDecompositions.Data

@[expose] public section

/-! Completing a compatible partial tuple of axes. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Cube

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {b : ℕ}

def Compatible (f : Fin b → A) (s : Finset (Fin b)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (M.supp (f i)) (M.supp (f j))

def options (f : Fin b → A) (s : Finset (Fin b)) : Finset A :=
  univ \ s.biUnion fun i => univ.filter fun t => ¬ Disjoint (M.supp (f i)) (M.supp t)

theorem mem_options {f : Fin b → A} {s : Finset (Fin b)} {t : A} :
    t ∈ options M f s ↔ ∀ i ∈ s, Disjoint (M.supp (f i)) (M.supp t) := by
  simp [options]

theorem many (hr : M.Room b) (f : Fin b → A) (s : Finset (Fin b)) :
    Fintype.card A ≤ 2 * (options M f s).card := by
  let B i := univ.filter fun t => ¬ Disjoint (M.supp (f i)) (M.supp t)
  have hc : 2 * b * (s.biUnion B).card ≤ b * Fintype.card A := calc
    _ ≤ 2 * b * ∑ i ∈ s, (B i).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i ∈ s, 2 * b * (B i).card := mul_sum ..
    _ ≤ ∑ _i ∈ s, Fintype.card A := sum_le_sum fun i _ => hr (f i)
    _ ≤ b * Fintype.card A := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa using card_le_univ s)
  rw [options, card_sdiff_of_subset (subset_univ _), card_univ]
  by_cases hb : b = 0
  · subst b
    rw [show s = ∅ by exact eq_empty_of_forall_notMem fun i => Fin.elim0 i]
    simp
    omega
  have hh : 2 * (s.biUnion B).card ≤ Fintype.card A := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hb)
    rwa [← mul_assoc, mul_comm b 2]
  change Fintype.card A ≤ 2 * (Fintype.card A - (s.biUnion B).card)
  omega

theorem write {f : Fin b → A} {s : Finset (Fin b)} {t : A} {j : Fin b}
    (hj : j ∉ s) (h : Compatible M f s) (ht : t ∈ options M f s) :
    Compatible M (Function.update f j t) (insert j s) := by
  have H := (mem_options M).mp ht
  intro i hi k hk hik
  by_cases ii : i = j
  · subst i
    have Hk := (mem_insert.mp hk).resolve_left hik.symm
    rw [Function.update_self,Function.update_of_ne hik.symm]
    exact (H k Hk).symm
  have Hi := (mem_insert.mp hi).resolve_left ii
  rw [Function.update_of_ne ii]
  by_cases kk : k = j
  · subst k
    rw [Function.update_self]
    exact H i Hi
  rw [Function.update_of_ne kk]
  exact h i Hi k ((mem_insert.mp hk).resolve_left kk) hik

def pool (b : ℕ) : Finset (Fin b → A) := univ.filter fun f => Compatible M f univ

theorem mem_pool {f : Fin b → A} :
    f ∈ pool M b ↔ ∀ i j, i ≠ j → Disjoint (M.supp (f i)) (M.supp (f j)) := by
  simp [pool,Compatible]

theorem pool_nonempty [Nonempty A] (hr : M.Room b) : (pool M b).Nonempty := by
  suffices h : ∀ s : Finset (Fin b), ∃ f, Compatible M f s by
    obtain ⟨f,hf⟩ := h univ
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary A, by simp [Compatible]⟩
  | @insert j s hj ih =>
    obtain ⟨f,hf⟩ := ih
    have hc := many M hr f s
    have hd := Fintype.card_pos (α:=A)
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (options M f s).card by omega)
    exact ⟨_,write M hj hf ht⟩

end Cube

end

end PermutationDecompositions
