module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Basic

/-!
# Signed star sums on a Latin square of odd order

A cell has one letter of each of three types. Any two letters of
different types determine the cell. All sums over cells are labelled sums.
-/

@[expose] public section

namespace ProperPlex.LatinParity

open Finset

/-- Data for the parity argument, using its intermediate size bound. -/
structure Data (E : Type) [Fintype E] (n K : ℕ) [NeZero n] where
  p : Fin 3 → E → Fin n
  hp : ∀ i b, i ≠ b → Function.Bijective (fun e => (p i e, p b e))
  ψ : Fin 3 → Fin n → ZMod n
  J : ℤ
  j : E → ℤ
  hmod : ∀ e, (∑ i, ψ i (p i e)) = (j e : ZMod n)
  hstar : ∀ i v, (∑ e, if p i e = v then j e else 0) = J
  hs : (∑ e, (j e).natAbs) ≤ n * K
  hK : 1 ≤ K
  wide : (2 * (4 * K)) ^ 3 < n
  ho : Odd n

variable {E : Type} [Fintype E] {n K : ℕ} [NeZero n]

/-- Number of occurrences of a label among letters of one type. -/
def Data.mult (d : Data E n K) (i : Fin 3) (t : ZMod n) : ℕ :=
  #{v | d.ψ i v = t}

/-- All label multiplicities are small. -/
def Data.Sparse (d : Data E n K) : Prop :=
  ∀ i t, 4 * K * d.mult i t ≤ n

/-- Split the problem according to the largest label multiplicity. -/
theorem parity_cases (d : Data E n K)
    (small : d.Sparse → Even d.J)
    (large : ∀ i t, n < 4 * K * d.mult i t → Even d.J) :
    Even d.J := by
  by_cases h : d.Sparse
  · exact small h
  · unfold Data.Sparse at h
    push Not at h
    obtain ⟨i, t, ht⟩ := h
    exact large i t ht

end ProperPlex.LatinParity
