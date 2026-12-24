module

public import Gray.Hypercube

/-!
# Basic definitions on the hypercube
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace RuskeySavage

open Finset SimpleGraph

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

def deg (F : Finset (Sym2 α)) (v : α) : ℕ := (F.filter (fun e => v ∈ e)).card

def verts (F : Finset (Sym2 α)) : Finset α := univ.filter (fun v => 0 < deg F v)

def uncovered (F : Finset (Sym2 α)) : Finset α := univ.filter (fun v => deg F v = 0)

def IsLoopless (F : Finset (Sym2 α)) : Prop := ∀ e ∈ F, ¬ e.IsDiag

def IsMatchingOf (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ v, deg M v ≤ 1

def IsPerfectMatchingOf (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  IsMatchingOf G M ∧ ∀ v, deg M v = 1

end Generic

abbrev V (n : ℕ) := Fin n → Bool

abbrev Q (n : ℕ) : SimpleGraph (V n) := Gray3.Q n

section Cube

variable {n : ℕ}

def flip (j : Fin n) (v : V n) : V n := Function.update v j (!v j)

def wt (v : V n) : ℕ := (univ.filter (fun i => v i = true)).card

def IsEvenV (v : V n) : Prop := Even (wt v)

instance (v : V n) : Decidable (IsEvenV v) := inferInstanceAs (Decidable (Even _))

def IsDir (j : Fin n) (e : Sym2 (V n)) : Prop := ∃ v, e = s(v, flip j v)

end Cube

section Fibers

variable {n : ℕ}

def proj (D : Finset (Fin n)) (v : V n) : V n := fun i => if i ∈ D then false else v i

def IsIndex (D : Finset (Fin n)) (y : V n) : Prop := ∀ i ∈ D, y i = false

end Fibers

end RuskeySavage
