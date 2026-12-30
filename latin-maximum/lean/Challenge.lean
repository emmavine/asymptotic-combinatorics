module

public import Mathlib

@[expose] public section

/-!
# The maximum number of transversals in a Latin square

The seven exercises below state Theorems 1.1 to 1.3 and Proposition 3.2.
Each counts sets of cells, with no ordering of the chosen cells.
-/

namespace NearTransversals

open Finset

abbrev Square (n : ℕ) := Fin n → Fin n → Fin n
abbrev Cell (n : ℕ) := Fin n × Fin n

/-- Each row and each column is a bijection onto the symbols.
Adapted from latin-marginals, Marginals.Statement. -/
def IsLatin {n : ℕ} (L : Square n) : Prop :=
  (∀ i, Function.Bijective fun j => L i j) ∧ (∀ j, Function.Bijective fun i => L i j)

instance {n : ℕ} : DecidablePred (IsLatin (n := n)) := fun _ => by
  unfold IsLatin
  infer_instance

/-- A set of cells has as many distinct rows, columns and symbols as cells. -/
def Compatible {n : ℕ} (L : Square n) (S : Finset (Cell n)) : Prop :=
  (S.image Prod.fst).card = S.card ∧ (S.image Prod.snd).card = S.card ∧
  (S.image fun c => L c.1 c.2).card = S.card

instance {n : ℕ} (L : Square n) : DecidablePred (Compatible L) := fun _ => by
  unfold Compatible
  infer_instance

def transversals {n : ℕ} (L : Square n) (k : ℕ) : Finset (Finset (Cell n)) :=
  (univ.powersetCard k).filter (Compatible L)

/-- The number T_k(L) of unordered partial transversals. -/
def count {n : ℕ} (L : Square n) (k : ℕ) : ℕ := (transversals L k).card

noncomputable section

/-- The falling factorial (n)_k, viewed as a real number. -/
def falling (n k : ℕ) : ℝ := n.descFactorial k

def latinFactor (n k : ℕ) : ℝ :=
  falling n k ^ 3 / ((k.factorial : ℝ) * (n : ℝ) ^ k)

end

end NearTransversals

namespace PerfectCovers

open NearTransversals Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

open Filter Topology

/-- At positive orders this equals exp(-1/2) times (n!)² divided by n^(n-1). -/
def latinTop (n : ℕ) : ℝ := (n : ℝ) * Real.exp (-(1:ℝ)/2) * latinFactor n n

/-- The maximum is over all Latin squares, with their labels left in place. -/
def maximumCount (n : ℕ) : ℕ :=
  (univ.filter (fun L : Square n => IsLatin L)).sup (fun L => count L n)

variable {n : ℕ}

/-- The bijections label the rows, columns and symbols independently.
The last sum runs through all group elements exactly once. -/
def Admissible (L : Square n) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (a b c : Fin n ≃ G),
    (∀ i j, c (L i j) = a i + b j) ∧ ∑ i, a i = 0

def editSet (L M : Square n) : Finset (Cell n) :=
  univ.filter fun c => L c.1 c.2 ≠ M c.1 c.2

def editDistance (L M : Square n) : ℕ := (editSet L M).card

section

-- Lean shares the certificate for the numeral 2 within a module. The two
-- proof modules each generate a copy. Give this copy its original name
-- so that both the certificate and the formula below agree literally.
@[local instance] theorem MaximumAllOrders._proof_1 : (1 + 1).AtLeastTwo :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

/-- A fixed positive gap above half precedes both constants. -/
def HalfStability : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : Square n,
    IsLatin L → (1/2+δ)*latinTop n ≤ (count L n : ℝ) →
      ∃ A : Square n, Admissible A ∧ (editDistance L A : ℝ) ≤ C*n

end

/-- All Latin squares of the given order are competitors. -/
def Maximizes {n : ℕ} (L : Square n) : Prop :=
  IsLatin L ∧ ∀ M : Square n, IsLatin M → count M n ≤ count L n

def AdmissibleMaximizers : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, Odd n ∨ 4 ∣ n →
    (∃ L : Square n, Maximizes L) ∧ ∀ L : Square n, Maximizes L → Admissible L

/-- A uniform first-order bound for arbitrary pairs of Latin squares. -/
def EditBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L M : Square n, IsLatin L → IsLatin M →
    |(count L n : ℝ) - (count M n : ℝ)| ≤ C * editDistance L M / n * latinTop n

/-- Uniform local cost relative to the number of transversals in the unedited table. -/
def EditCost : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible A →
    |(count L n : ℝ) - (count A n : ℝ) * (1 - (editDistance L A : ℝ) / n)| ≤
      C * ((editDistance L A : ℝ) / n)^2 * count A n

def StrictLoss : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L A : Square n, IsLatin L → Admissible A →
    0 < editDistance L A → (editDistance L A : ℝ) ≤ η * n → count L n < count A n

/-- Theorem 1.1. A single limit covers all orders. -/
theorem maximum_limit :
    Tendsto (fun n : ℕ => (maximumCount n:ℝ) / latinTop n -
      (if n % 4 = 2 then 1/2 else 1)) atTop (𝓝 0) := by
  sorry

/-- Theorem 1.2. The gap is fixed before the constant and the order threshold. -/
theorem half_stability : HalfStability := by
  sorry

/-- Theorem 1.3, first part. For sequences take the filter atTop on the natural numbers. -/
theorem stability_iff {ι : Type*} {f : Filter ι} {m : ι → ℕ} (hm : Tendsto m f atTop)
    (L : ∀ i, Square (m i)) (hL : ∀ᶠ i in f, IsLatin (L i)) :
    Tendsto (fun i => (count (L i) (m i):ℝ) / latinTop (m i)) f (𝓝 1) ↔
      ∃ A : ∀ i, Square (m i), (∀ᶠ i in f, Admissible (A i)) ∧
        Tendsto (fun i => (editDistance (L i) (A i):ℝ) / m i) f (𝓝 0) := by
  sorry

/-- Theorem 1.3, second part. This leaves the comparison of admissible groups open. -/
theorem admissible_maximizers : AdmissibleMaximizers := by
  sorry

/-- Proposition 3.2, first bound. Both squares are arbitrary Latin squares. -/
theorem edit_bound : EditBound := by
  sorry

/-- Proposition 3.2, second bound. The reference square is admissible. -/
theorem edit_cost_direct : EditCost := by
  sorry

/-- Proposition 3.2. A small nonempty edit strictly decreases the count. -/
theorem strict_loss_direct : StrictLoss := by
  sorry

end

end PerfectCovers
