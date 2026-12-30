module

public import PermutationDecompositions.Cube.Switch

@[expose] public section

/-! The cube action and the coordinates which detect it. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

namespace Cube

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {b : ℕ}

abbrev Tuple (M : Moves G A ι) (b : ℕ) := ↥(pool M b)

/-- Acting along the axes in a subset. -/
def shift (f : Tuple M b) (P : Finset (Fin b)) : Equiv.Perm V :=
  P.noncommProd (fun i => M.step (f.1 i))
    (fun _ _ _ _ h => M.commute _ _ ((mem_pool M).mp f.2 _ _ h))

variable {M}

theorem shift_insert (f : Tuple M b) {P : Finset (Fin b)} {j : Fin b} (hj : j ∉ P) (x : V) :
    shift M f (insert j P) x = M.step (f.1 j) (shift M f P x) := by
  exact congrArg (fun p : Equiv.Perm V => p x)
    (noncommProd_insert_of_notMem P j (fun i => M.step (f.1 i))
      (fun _ _ _ _ h => M.commute _ _ ((mem_pool M).mp f.2 _ _ h)) hj)

theorem shift_empty (f : Tuple M b) : shift M f ∅ = 1 :=
  noncommProd_empty (fun i => M.step (f.1 i)) _

theorem same_axes (f g : Tuple M b) {P : Finset (Fin b)} (h : ∀ i ∈ P, f.1 i = g.1 i) :
    shift M f P = shift M g P := by
  exact noncommProd_congr rfl (fun i hi => congrArg M.step (h i hi)) _

theorem fixed (f : Tuple M b) (x : V) (i : ι) (P : Finset (Fin b))
    (h : ∀ j ∈ P, i ∉ M.supp (f.1 j)) :
    M.coord (shift M f P x) i = M.coord x i := by
  induction P using Finset.induction_on with
  | empty => rw [shift_empty]; rfl
  | @insert j P hj ih =>
    rw [shift_insert f hj]
    refine Eq.trans ?_ (ih fun k hk => h k (mem_insert_of_mem hk))
    exact not_ne_iff.mp (mt (M.changes _ _ i).mp (h j (mem_insert_self _ _)))

theorem detects (f : Tuple M b) (x : V) (P : Finset (Fin b)) (j : Fin b)
    {i : ι} (hi : i ∈ M.supp (f.1 j)) :
    M.coord (shift M f P x) i ≠ M.coord x i ↔ j ∈ P := by
  have hj : ∀ k, j ≠ k → i ∉ M.supp (f.1 k) := fun k h =>
    disjoint_left.mp ((mem_pool M).mp f.2 j k h) hi
  constructor
  · intro hn
    by_contra h
    exact hn (fixed f x i P (fun k hk => hj k (ne_of_mem_of_not_mem hk h).symm))
  · intro h
    have e := fixed f x i (P.erase j) (fun k hk => hj k (mem_erase.mp hk).1.symm)
    have h' := (M.changes (f.1 j) (shift M f (P.erase j) x) i).mpr hi
    rw [← shift_insert f (notMem_erase j P), insert_erase h, e] at h'
    exact h'

theorem injective (f : Tuple M b) (x : V) : Function.Injective (fun P => shift M f P x) := by
  intro P Q e
  change shift M f P x = shift M f Q x at e
  ext j
  obtain ⟨i,hi⟩ := M.moves (f.1 j)
  rw [← detects f x P j hi, ← detects f x Q j hi, e]

theorem step (f : Tuple M b) (x : V) {P Q : Finset (Fin b)} (hPQ : P ⊆ Q)
    (hc : Q.card = P.card + 1) : G.Adj (shift M f P x) (shift M f Q x) := by
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (Q \ P).card = 1 by rw [card_sdiff_of_subset hPQ,hc];omega)
  have he : Q = insert j P := by
    calc
      Q = (Q \ P) ∪ P := (sdiff_union_of_subset hPQ).symm
      _ = _ := by simp [hj]
  have hn := (mem_sdiff.mp (show j ∈ Q \ P by rw [hj];simp)).2
  rw [he,shift_insert f hn]
  exact M.adjacent _ _

end Cube

end

end PermutationDecompositions
