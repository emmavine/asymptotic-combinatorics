module

public import RainbowMatchings.Read.Colours

@[expose] public section

/-! The square-free test separates the vertices and the assigned colours. -/

namespace RainbowMatchings

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open NearTransversals NearTransversals.Prox NearTransversals.Contour SteinerMatchings ArrayPermanents.Direct ArrayPermanents.Multi Model NearTransversals.Moments

namespace Reading

variable {n j m : ℕ} {s : Fin n}

def vertices (v : Fin j → Tile n) (i : Fin j × Fin 2) : Fin n :=
  if i.2 = 0 then (v i.1).1 else (v i.1).2.1

def labels (v : Fin j → Tile n) (i : Fin j) := (v i).2.2

def edges (v : Fin j → Tile n) (x : Plane n) :=
  (∏ i, letter x (v i).1 * letter x (v i).2.1) * Laws.linear x^(n-2*j)

theorem vertex_read (hn : 0 < n) (hj : 2*j ≤ n) (v : Fin j → Tile n) :
    reading (edges v) =
      if Function.Injective (vertices v) then weight n (2*j) else 0 := by
  have hc : Fintype.card (Fin j × Fin 2) = 2*j := by simp [Nat.mul_comm]
  have H := plain_read hn (vertices v) (hc.symm ▸ hj)
  unfold edges
  simp only [hc,Fintype.prod_prod_type,Fin.prod_univ_two] at H
  exact H

def word (s : Fin n) (v : Fin j → Tile n) (m : ℕ) (u : PairVec n) :=
  edges v (blocks u 0) * cword s (labels v) m (blocks u 1)

def readFactor (n m j : ℕ) := weight n (2*j) * price n m j

theorem word_read (hm : n = 2*m) (hj : j ≤ m) (s : Fin n) (v : Fin j → Tile n) :
    ArrayPermanents.Multi.pair (word s v m) ArrayPermanents.Multi.test =
      reading (edges v) * reading (cword s (labels v) m) := by
  let f : Fin 2 → Plane n → ℂ := fun i =>
    if i = 0 then edges v else cword s (labels v) m
  have H := ArrayPermanents.Multi.pair_test f
  simp only [Fin.prod_univ_two] at H
  exact H

theorem word_eq (hm : n = 2*m) (hj : j ≤ m) (s : Fin n) (v : Fin j → Tile n)
    (hs : ∀ i, labels v i ≠ s) :
    ArrayPermanents.Multi.pair (word s v m) ArrayPermanents.Multi.test =
      if Function.Injective (vertices v) ∧ Function.Injective (labels v) then
        readFactor n m j else 0 := by
  rw [word_read hm hj,vertex_read (Fin.pos s) (by omega),cword_read hm hj hs]
  simp only [readFactor]
  split_ifs <;> simp_all

end Reading

end

end RainbowMatchings
