module

public import LatinPlexes.Statement
public import PerfectCovers.Groups.Statement

@[expose] public section

/-! Full plexes, indexed by a fixed positive degree. -/

namespace PlexMaximum

open Finset
open NearTransversals (Square Cell IsLatin)
open PerfectCovers (editDistance)
open LatinPlexes (full fullScale)
open scoped Classical

noncomputable section

/-- The reference count includes the exponential correction. -/
def top (n r : ℕ) : ℝ := n * fullScale n r

/-- The supremum runs over all labelled Latin squares of the given order. -/
def maximumCount (n r : ℕ) : ℕ :=
  (univ.filter (fun L : Square n => IsLatin L)).sup (fun L => full L r)

variable {n : ℕ}

/-- Independent labellings of rows, columns and symbols.
The group sum need only vanish after multiplication by the index. -/
def Admissible (r : ℕ) (L : Square n) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (a b c : Fin n ≃ G),
    (∀ i j, c (L i j) = a i + b j) ∧ r • (∑ i, a i) = 0

def Maximizes (r : ℕ) (L : Square n) : Prop :=
  IsLatin L ∧ ∀ M : Square n, IsLatin M → full M r ≤ full L r

/-- Every admissible table attains the reference count asymptotically. -/
def Sharp (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ A : Square n, Admissible r A →
    |(full A r : ℝ) - top n r| ≤ ε * top n r

/-- The positive gap above one half is fixed before the two constants. -/
def HalfStability (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n,
    IsLatin L → (1/2+δ) * top n r ≤ (full L r : ℝ) →
      ∃ A : Square n, Admissible r A ∧ (editDistance L A : ℝ) ≤ C*n

def AdmissibleMaximizers (r : ℕ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Even r ∨ Odd n ∨ 4 ∣ n →
    (∃ L : Square n, Maximizes r L) ∧ ∀ L : Square n, Maximizes r L → Admissible r L

/-- The distance counts changed cells, with no division by the order. -/
def EditBound (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L M : Square n, IsLatin L → IsLatin M →
    |(full L r : ℝ) - full M r| ≤ C * editDistance L M / n * top n r

/-- A uniform expansion at every admissible table. -/
def EditCost (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible r A →
    |(full L r : ℝ) - (full A r : ℝ) * (1 - (r:ℝ) * editDistance L A / n)| ≤
      C * ((editDistance L A : ℝ) / n)^2 * full A r

def StrictLoss (r : ℕ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible r A →
    0 < editDistance L A → (editDistance L A : ℝ) ≤ η * n → full L r < full A r

/-- The sum is in the abelianization and includes all elements with multiplicity. -/
def GroupCondition (r : ℕ) (G : Type) [Group G] [Fintype G] : Prop :=
  (∏ g : G, Abelianization.of g)^r = 1

/-- The reference scale for a group uses the actual order of its abelianization. -/
def GroupEstimate (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    ∀ (G : Type) [Group G] [Fintype G] (e : G ≃ Fin n), GroupCondition r G →
      let q := Nat.card (Abelianization G)
      |(full (LatinPlexes.table e) r : ℝ) - q * fullScale n r| ≤ ε * (q * fullScale n r)

end

end PlexMaximum
