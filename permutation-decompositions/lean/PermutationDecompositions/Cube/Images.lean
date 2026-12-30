module

public import PermutationDecompositions.Cube.Action

@[expose] public section

/-! Prescribing two images determines a missing axis. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Cube

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {b : ℕ}

/-- Tuples on which two prescribed images can occur, ignoring the initial side. -/
def hits (P Q : Finset (Fin b)) (x y : V) : Finset (Fin b → A) :=
  (pool M b).filter fun f => ∃ (hf : f ∈ pool M b) (z : V),
    shift M ⟨f,hf⟩ P z = x ∧ shift M ⟨f,hf⟩ Q z = y

theorem hits_comm (P Q : Finset (Fin b)) (x y : V) :
    hits M P Q x y = hits M Q P y x := by
  ext
  simp only [hits,mem_filter,and_comm]

theorem determines {P Q : Finset (Fin b)} {j : Fin b} (hp : j ∉ P) (hq : j ∈ Q)
    {x y : V} (f : Fin b → A) (hf : f ∈ hits M P Q x y)
    (g : Fin b → A) (hg : g ∈ hits M P Q x y)
    (he : ∀ i, i ≠ j → f i = g i) : f = g := by
  obtain ⟨hf,z,h1,h2⟩ := (mem_filter.mp hf).2
  obtain ⟨hg,w,k1,k2⟩ := (mem_filter.mp hg).2
  let F : Tuple M b := ⟨f,hf⟩
  let U : Tuple M b := ⟨g,hg⟩
  have hh (S : Finset (Fin b)) (h : j ∉ S) : shift M F S = shift M U S :=
    same_axes F U fun i hi => he i (ne_of_mem_of_not_mem hi h)
  have hw : z = w := by
    apply (shift M U P).injective
    rw [k1, ← hh P hp]
    exact h1
  subst w
  have eq : shift M F Q z = shift M U Q z := h2.trans k2.symm
  let R := Q.erase j
  have hR : j ∉ R := notMem_erase _ _
  have hev (u : Tuple M b) : shift M u Q z = M.step (u.1 j) (shift M u R z) := by
    rw [← shift_insert u hR, show insert j R = Q from insert_erase hq]
  rw [hev F,hev U,hh R hR] at eq
  have hx : f j = g j := M.distinct (shift M U R z) eq
  exact funext fun i => if h : i = j then h.symm ▸ hx else he i h

theorem few (hr : M.Room b) {P Q : Finset (Fin b)} (hne : P ≠ Q) (x y : V) :
    (hits M P Q x y).card * Fintype.card A ≤ 2 * (pool M b).card := by
  by_cases h : Q ⊆ P
  · have hh : ¬ P ⊆ Q := fun hh => hne (Subset.antisymm hh h)
    obtain ⟨j,hp,hq⟩ := not_subset.mp hh
    rw [hits_comm]
    exact rare M hr j _ (filter_subset _ _) (determines M hq hp)
  · obtain ⟨j,hq,hp⟩ := not_subset.mp h
    exact rare M hr j _ (filter_subset _ _) (determines M hp hq)

end Cube

end

end PermutationDecompositions
