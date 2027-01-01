module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! Proper plexes in Latin squares and Steiner triple systems. -/

namespace ProperPlex
open Finset

abbrev Square (n : ℕ) := Fin n → Fin n → Fin n
abbrev System (n : ℕ) := Finset (Finset (Fin n))

variable {n m : ℕ}

/-- The symbol in each column and in each row is a permutation of the alphabet. -/
def IsLatin (L : Square n) : Prop :=
  (∀ a, Function.Bijective (L a)) ∧ (∀ b, Function.Bijective fun a => L a b)

/-- A family of triples in which each pair of distinct points lies in exactly one triple. -/
def IsSteiner (B : System n) : Prop :=
  (∀ e ∈ B, e.card = 3) ∧
  ∀ a b : Fin n, a ≠ b → (B.filter fun e => a ∈ e ∧ b ∈ e).card = 1

/-- Row, column and symbol are three disjoint copies of the alphabet. -/
def latin (L : Square n) (e : Fin n × Fin n) : Finset (Fin 3 × Fin n) :=
  {(0, e.1), (1, e.2), (2, L e.1 e.2)}

/-- There is one cell for each block of the given system. -/
def steiner (B : System n) (e : B) : Finset (Fin n) := e.val

section Incidences
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (A : E → Finset V)

def degree (s : Finset E) (v : V) : ℕ := (s.filter fun e => v ∈ A e).card

/-- Every letter occurs exactly k times. The chosen cells form a set. -/
def Plex (k : ℕ) (s : Finset E) : Prop := ∀ v, degree A s v = k

instance (k : ℕ) : DecidablePred (Plex A k) := fun s => by
  unfold Plex
  infer_instance

/-- A colouring of all cells represents an ordered partition, even for equal sizes. -/
def Partition (k : Fin m → ℕ) (c : E → Fin m) : Prop :=
  ∀ i, Plex A (k i) (univ.filter fun e => c e = i)

instance (k : Fin m → ℕ) : DecidablePred (Partition A k) := fun c => by
  unfold Partition
  infer_instance

def plexCount (k : ℕ) : ℕ := (univ.filter (Plex A k)).card

def partitionCount [DecidableEq E] (k : Fin m → ℕ) : ℕ := (univ.filter (Partition A k)).card

end Incidences

noncomputable section

def entropy (ρ : ℕ) (k : Fin m → ℕ) : ℝ :=
  -∑ i, ((k i : ℝ) / ρ) * Real.log ((k i : ℝ) / ρ)

def binaryEntropy (ρ k : ℕ) : ℝ :=
  let p := (k : ℝ) / ρ;
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- The counting error is in the exponent per cell. -/
def Estimate (ε H : ℝ) (N count : ℕ) : Prop :=
  Real.exp ((H - ε) * N) ≤ (count : ℝ) ∧
    (count : ℝ) ≤ Real.exp ((H + ε) * N)

def PartSizes (α : ℝ) (ρ : ℕ) (ok : ℕ → Prop) (k : Fin m → ℕ) : Prop :=
  (∑ i, k i) = ρ ∧ (∀ i, α * ρ ≤ (k i : ℝ) ∧ ok (k i)) ∧
  ∃ i, (1 / 3 + α) * ρ ≤ (k i : ℝ)

def Dense (α : ℝ) (ρ k : ℕ) : Prop :=
  α * ρ ≤ (k : ℝ) ∧ (k : ℝ) ≤ (1 - α) * ρ

def latinOK (n k : ℕ) : Prop := Odd n ∨ Even k
def steinerOK (n k : ℕ) : Prop := 3 ∣ k * n

section Conclusions
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (A : E → Finset V)

def PartConclusion [DecidableEq E] (ε : ℝ) (ρ : ℕ) (k : Fin m → ℕ) : Prop :=
  (∃ c, Partition A k c) ∧
    Estimate ε (entropy ρ k) (Fintype.card E) (partitionCount A k)

def PlexConclusion (ε : ℝ) (ρ k : ℕ) : Prop :=
  (∃ s, Plex A k s) ∧
    Estimate ε (binaryEntropy ρ k) (Fintype.card E) (plexCount A k)

end Conclusions

/-- Theorem 1.3. The same threshold works for every object and every size vector. -/
def OrderedPartitions : Prop :=
  ∀ α : ℝ, 0 < α → ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : Fin m → ℕ,
        PartSizes α n (latinOK n) k → PartConclusion (latin L) ε n k) ∧
      (∀ B : System n, IsSteiner B → ∀ k : Fin m → ℕ,
        PartSizes α ((n - 1) / 2) (steinerOK n) k →
          PartConclusion (steiner B) ε ((n - 1) / 2) k)

/-- Theorem 1.1. Includes both parities of Latin squares and all Steiner orders. -/
def DensePlexes : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : ℕ,
        Dense α n k → latinOK n k → PlexConclusion (latin L) ε n k) ∧
      (∀ B : System n, IsSteiner B → ∀ k : ℕ,
        Dense α ((n - 1) / 2) k → steinerOK n k →
          PlexConclusion (steiner B) ε ((n - 1) / 2) k)

/-- The two proper plexes are exhibited as a set and its complement. -/
def Pula : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : Square n, IsLatin L →
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      ∃ s, Plex (latin L) k s ∧ Plex (latin L) (n - k) (univ \ s)

/-- Every even order has a single square excluding every odd size. -/
def LatinObstruction : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∃ L : Square n, IsLatin L ∧
    ∀ k : ℕ, Odd k → ∀ s, ¬ Plex (latin L) k s

def SteinerObstruction : Prop :=
  ∀ n : ℕ, ∀ B : System n, IsSteiner B → ∀ k s, Plex (steiner B) k s →
    3 * s.card = k * n ∧ 3 ∣ k * n

end
end ProperPlex
