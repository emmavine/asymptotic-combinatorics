module

public import PermutationDecompositions.Cube.Count
public import Decomp.Graphs.Law

@[expose] public section

/-! The pushforward of the uniform law of draws. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Realization Decomp.Graphs

namespace Cube

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {b : ℕ}

variable {I J : Finset V} {Z : Type} [Fintype Z] [DecidableEq Z]

def draw (I : Finset V) (F : Z → Finset (Fin b)) (z : Draw M I b) (p : Z) :=
  atSet (F p) z

variable (I) (F : Z → Finset (Fin b))

theorem prob_card (E : (Z → V) → Prop) [DecidablePred E] :
    prob (push (draw M I F)) E =
      ((univ.filter fun z => E (draw M I F z)).card : ℝ) / ((pool M b).card * (I.card : ℝ)) := by
  rw [prob_push,card_filter]
  simp only [Draw,Tuple,Fintype.card_prod,Fintype.card_coe]
  push_cast
  refine congrArg (fun z : ℝ => z / ((pool M b).card * (I.card : ℝ))) (sum_congr rfl ?_)
  intro z _
  split_ifs <;> rfl

variable {M I F} [Nonempty A]

theorem one_prob (h : Sides G I J) (hr : M.Room b) (F : Z → Finset (Fin b))
    (p : Z) {x : V} (hx : x ∈ side I J (F p)) :
    prob (push (draw M I F)) (fun φ => φ p = x) = 1 / (I.card : ℝ) := by
  have hc : 0 < (pool M b).card := card_pos.mpr (pool_nonempty M hr)
  have hi := card_pos.mpr h.inhabited
  rw [prob_card]
  change ((univ.filter fun z : Draw M I b => atSet (F p) z = x).card : ℝ) / _ = _
  rw [one_count h (F p) hx]
  field_simp

theorem two_prob (h : Sides G I J) (hr : M.Room b) (F : Z → Finset (Fin b))
    {p q : Z} (hd : F p ≠ F q) (x y : V) :
    prob (push (draw M I F)) (fun φ => φ p = x ∧ φ q = y) ≤
      2 / ((I.card : ℝ) * Fintype.card A) := by
  have hc : 0 < (pool M b).card := card_pos.mpr (pool_nonempty M hr)
  have hi := card_pos.mpr h.inhabited
  have ha := Fintype.card_pos (α:=A)
  have he := (Nat.mul_le_mul_right (Fintype.card A)
    (pair_count (M:=M) (I:=I) (F p) (F q) x y)).trans (few M hr hd x y)
  rw [prob_card]
  change ((univ.filter fun z : Draw M I b => atSet (F p) z = x ∧ atSet (F q) z = y).card : ℝ) /
    _ ≤ _
  field_simp
  rw [Nat.mul_comm 2] at he
  exact_mod_cast he

end Cube

end

end PermutationDecompositions
