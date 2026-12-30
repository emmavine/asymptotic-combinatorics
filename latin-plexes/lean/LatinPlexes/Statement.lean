module

public import Mathlib

@[expose] public section

/-! Counting sets of cells in a Latin square with bounded degrees. -/

namespace LatinPlexes

open Finset
open scoped BigOperators Classical ComplexConjugate

noncomputable section

abbrev Square (n : ℕ) := Fin n → Fin n → Fin n
abbrev Cell (n : ℕ) := Fin n × Fin n

def IsLatin {n : ℕ} (L : Square n) : Prop :=
  (∀ x, Function.Bijective (L x)) ∧ (∀ y, Function.Bijective fun x => L x y)

/-- The three labels are the row, the column and the symbol. -/
def label {n : ℕ} (L : Square n) (i : Fin 3) (e : Cell n) : Fin n :=
  ![e.1, e.2, L e.1 e.2] i

def degree {n : ℕ} (L : Square n) (S : Finset (Cell n)) (i : Fin 3) (x : Fin n) : ℕ :=
  (S.filter fun e => label L i e = x).card

/-- At most r incidences per row, per column and per symbol. -/
def Bounded {n : ℕ} (L : Square n) (r : ℕ) (S : Finset (Cell n)) : Prop :=
  ∀ i x, degree L S i x ≤ r

instance {n : ℕ} (L : Square n) (r : ℕ) : DecidablePred (Bounded L r) := by
  intro S
  unfold Bounded
  infer_instance

/-- The selected cells form an unordered set, with no repetitions. -/
def plexes {n : ℕ} (L : Square n) (r k : ℕ) : Finset (Finset (Cell n)) :=
  (univ.powersetCard k).filter (Bounded L r)

def count {n : ℕ} (L : Square n) (r k : ℕ) : ℕ := (plexes L r k).card

/-- At size r * n, all three sets of degree bounds must be tight. -/
def full {n : ℕ} (L : Square n) (r : ℕ) : ℕ := count L r (r*n)

def correction (r : ℕ) : ℝ :=
  Real.exp (-(1 + ((r : ℝ)-1)^3) / (2*r))

def scale (n r k : ℕ) : ℝ :=
  (r : ℝ)^k * (↑((r*n).descFactorial k) : ℝ)^3 /
    ((k.factorial : ℝ) * ((r*n : ℕ) : ℝ)^k * (r.factorial : ℝ)^(3*n)) * correction r

def fullScale (n r : ℕ) : ℝ :=
  (↑((r*n).factorial) : ℝ)^2 /
    ((n : ℝ)^(r*n) * (r.factorial : ℝ)^(3*n)) * correction r

/-- A multiplication table labelled by the elements of Fin n. -/
def table {n : ℕ} {G : Type} [Group G] (e : G ≃ Fin n) : Square n :=
  fun i j => e (e.symm i * e.symm j)

def UniversalUpper : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
    ∀ L : Square n, IsLatin L →
      (full L r : ℝ) ≤ (1+ε) * n * fullScale n r

def AbelianSharp : Prop :=
  ∀ r : ℕ, 1 ≤ r → Even r → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
    ∀ (G : Type) [CommGroup G] (e : G ≃ Fin n),
      |(full (table e) r : ℝ) - n * fullScale n r| ≤ ε * (n * fullScale n r)

def GroupEstimate : Prop :=
  ∀ r : ℕ, 1 ≤ r → Even r → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
    ∀ (G : Type) [Group G] (e : G ≃ Fin n),
      let q := Nat.card (Abelianization G)
      |(full (table e) r : ℝ) - q * fullScale n r| ≤ ε * (q * fullScale n r)

def PartialEstimate : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ h : ℕ, 1 ≤ h → ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ h ≤ r*n₀ ∧ ∀ n ≥ n₀, ∀ L : Square n, IsLatin L →
      let k := r*n-h
      |(count L r k : ℝ) - scale n r k| ≤ ε * scale n r k

def OneShort : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ L : Square n, IsLatin L →
    ∃ S : Finset (Cell n), S.card = r*n-1 ∧ Bounded L r S

end

end LatinPlexes
