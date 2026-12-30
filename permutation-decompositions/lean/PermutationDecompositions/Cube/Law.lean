module

public import PermutationDecompositions.Cube.Random
public import Decomp.Commutator.Embedding

@[expose] public section

/-! Conditioning and adjacent levels. -/

namespace PermutationDecompositions

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Realization Decomp Decomp.Graphs Decomp.Commutator

namespace Cube

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} (M : Moves G A ι) {b : ℕ}

variable {M} {I J : Finset V} [Nonempty A] {Z : Type} [Fintype Z] [DecidableEq Z]

theorem partner (h : Sides G I J) (hr : M.Room b) (F : Z → Finset (Fin b))
    {p q : Z} (hd : F p ≠ F q) (x y : V) {r : ℝ} (hr' : 2 / (Fintype.card A : ℝ) ≤ r) :
    prob (push (draw M I F)) (fun φ => φ p = x ∧ φ q = y) ≤
      r * prob (push (draw M I F)) (fun φ => φ p = x) := by
  by_cases hx : x ∈ side I J (F p)
  · rw [one_prob h hr F p hx]
    refine (two_prob h hr F hd _ _).trans ?_
    rw [show 2 / ((I.card : ℝ) * Fintype.card A) = (2 / (Fintype.card A : ℝ)) / I.card by ring, mul_one_div]
    exact div_le_div_of_nonneg_right hr' (by positivity)
  have he (z : Draw M I b) : draw M I F z p ≠ x := fun e => hx (by
    rw [← e]
    exact (color h z.1 (F p) z.2.1).mpr z.2.2)
  rw [prob_push,prob_push]
  simp [he]

theorem walkNN (G : SimpleGraph V) (d : ℕ) (x y : V) : 0 ≤ walkMatrix G d x y := by
  unfold walkMatrix
  split <;> positivity

def subset (p : Vertex) : Finset (Fin 1701) := commutatorEmbedding.toSet p

theorem lower (I J : Finset V) {p : Vertex} (hp : Even (commutator.stage p)) :
    side I J (subset p) = I := by
  have he : (subset p).card = 850 := commutatorEmbedding.card_even p hp
  rw [side,he,if_pos (by decide : Even 850)]

theorem upper (I J : Finset V) {p : Vertex} (hp : Odd (commutator.stage p)) :
    side I J (subset p) = J := by
  have he : (subset p).card = 851 := commutatorEmbedding.card_odd p hp
  rw [side,he,if_neg (by decide : ¬ Even 851)]

theorem adjacent (f : Tuple M 1701) (x : V) {p q : Vertex} (h : commutator.Arc p q) :
    G.Adj (shift M f (subset p) x) (shift M f (subset q) x) := by
  have hs := h.stage_succ
  have hp := commutatorEmbedding.card p
  have hq := commutatorEmbedding.card q
  unfold subset
  split_ifs at hp hq <;> try omega
  all_goals rcases commutatorEmbedding.arc p q h with he | he
  all_goals have := card_le_card he
  all_goals first | (exact step f x he (by omega)) |
    (exact (step f x he (by omega)).symm)

end Cube

end

end PermutationDecompositions
