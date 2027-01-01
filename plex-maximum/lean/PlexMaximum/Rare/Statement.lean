module

public import PlexMaximum.Recovery.Scale

@[expose] public section

/-! A weighted bound for a family of perfect three-partite matchings. -/

namespace PlexMaximum.Rare

open NearTransversals Finset
open scoped Classical

noncomputable section

open LatinPlexes (full)

abbrev Matching (m : ℕ) := Equiv.Perm (Fin m) × Equiv.Perm (Fin m)
abbrev Weight (m : ℕ) := Fin m → Fin m → Fin m → ℝ

variable {m : ℕ}

def productAt (w : Weight m) (p : Matching m) : ℝ :=
  ∏ i, w i (p.1 i) (p.2 i)

structure Regular (w : Weight m) (S : Finset (Matching m)) : Prop where
  nonneg : ∀ i j k, 0 ≤ w i j k
  total : ∀ i, ∑ j, ∑ k, w i j k ≤ 2*(m:ℝ)
  column : ∀ i j, ∑ k, w i j k ≤ 4
  symbol : ∀ i k, ∑ j, w i j k ≤ 4
  collision : ∀ p ∈ S, ∀ i, ∑ j, w i (p.1 j) (p.2 j) ≤ 4
  positive : ∀ p ∈ S, ∀ i, 0 < w i (p.1 i) (p.2 i)

/-- The priority of a row is uniform on the integers from one to m. -/
def budget (m : ℕ) : ℝ :=
  ∏ i ∈ range m, (2*(m:ℝ) * (((i:ℝ)+1)/m)^2 + 12)

def WeightedBound : Prop :=
  ∀ {m : ℕ}, 0 < m → ∀ {w : Weight m} {S : Finset (Matching m)}, Regular w S →
    ∑ p ∈ S, productAt w p ≤ budget m

abbrev Letter (q : ℕ) := ZMod q × ZMod 3

def twist {q : ℕ} (a : Fin (3*q) ≃ Letter q) : NearTransversals.Square (3*q) :=
  fun i j => a.symm ((a i).1 + (a j).1 + if (a i).2 = 0 ∧ (a j).2 = 0 then 1 else 0,
    (a i).2 + (a j).2)

def hit {q : ℕ} (a : Fin (3*q) ≃ Letter q)
    (T : Finset (LatinPlexes.Cell (3*q))) : ℕ :=
  (T.filter fun e => (a e.1).2 = (a e.2).2).card

def Profile : Prop :=
  ∀ {q : ℕ} [NeZero q] (a : Fin (3*q) ≃ Letter q),
    NearTransversals.IsLatin (twist a) ∧ ∀ T ∈ LatinPlexes.plexes (twist a) 2 (2*(3*q)),
      hit a T = 0 ∨ 3*q ≤ hit a T

def LiftBound : Prop :=
  WeightedBound → Profile →
    ∀ {q : ℕ} [NeZero q] (a : Fin (3*q) ≃ Letter q),
      (full (twist a) 2:ℝ) * (2:ℝ)^(3*(3*q)) * ((9:ℝ)/8)^(3*q) ≤
        2 * budget (2*(3*q))

end

end PlexMaximum.Rare
