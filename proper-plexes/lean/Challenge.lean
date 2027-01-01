module

public import Mathlib

@[expose] public section

/-!
# Proper plexes in Latin squares and Steiner triple systems

This file states the results using Mathlib alone. Each placeholder has a
proof with the same name and type in the library imported by Solution.
The order threshold is independent of the object and the admissible sizes.
Colour labels distinguish parts of equal size. All logarithms are natural.
-/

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

namespace ProperPlex.Rate
open Finset

noncomputable section

/-- Two explicit exponential bounds. The second size parameter is the cell count. -/
def Bounds (C : ℝ) (n N : ℕ) (H : ℝ) (count : ℕ) : Prop :=
  Real.exp (H * N - C * (n : ℝ)^2 / (Real.log n)^3) ≤ (count : ℝ) ∧
  (count : ℝ) ≤ Real.exp (H * N)

section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (A : E → Finset V)
    {m : ℕ}

def Ordered [DecidableEq E] (C : ℝ) (n ρ : ℕ) (k : Fin m → ℕ) : Prop :=
  Bounds C n (Fintype.card E) (entropy ρ k) (partitionCount A k)

def Single (C : ℝ) (n ρ k : ℕ) : Prop :=
  Bounds C n (Fintype.card E) (binaryEntropy ρ k) (plexCount A k)

end

/-- Quantitative form of the ordered count, uniform in the object and the sizes. -/
def OrderedRate : Prop :=
  ∀ α : ℝ, 0 < α → ∀ m : ℕ, 2 ≤ m →
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : Fin m → ℕ,
        PartSizes α n (latinOK n) k → Ordered (latin L) C n n k) ∧
      (∀ B : System n, IsSteiner B → ∀ k : Fin m → ℕ,
        PartSizes α ((n - 1) / 2) (steinerOK n) k →
          Ordered (steiner B) C n ((n - 1) / 2) k)

/-- The corresponding error for dense individual plexes. -/
def DenseRate : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : ℕ,
        Dense α n k → latinOK n k → Single (latin L) C n n k) ∧
      (∀ B : System n, IsSteiner B → ∀ k : ℕ,
        Dense α ((n - 1) / 2) k → steinerOK n k →
          Single (steiner B) C n ((n - 1) / 2) k)

end

end ProperPlex.Rate

namespace ProperPlex

open Finset

def cyclic (n : ℕ) : Square n := fun a b => a + b

/-! Theorem 1.1, Corollary 1.2 and Theorem 1.3. -/

theorem dense_plexes : DensePlexes := by sorry

theorem proper_plexes : Pula := by sorry

theorem ordered_partitions : OrderedPartitions := by sorry

/-! The uniform exponential bounds in (7.2). -/

theorem dense_rate : Rate.DenseRate := by sorry

theorem ordered_rate : Rate.OrderedRate := by sorry

/-! Sharpness in the central interval. -/

theorem cyclic_no_odd {n k : ℕ} (hn : 0 < n) (he : Even n) (hk : Odd k)
    (s : Finset (Fin n × Fin n)) : ¬ Plex (latin (cyclic n)) k s := by sorry

theorem latin_obstruction : LatinObstruction := by sorry

theorem steiner_obstruction : SteinerObstruction := by sorry

/-! Existence thresholds and the split into almost equal parts in odd order. -/

theorem ordered_existence (α : ℝ) (ha : 0 < α) (m : ℕ) (hm : 2 ≤ m) :
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : Fin m → ℕ,
        PartSizes α n (latinOK n) k → ∃ c, Partition (latin L) k c) ∧
      (∀ B : System n, IsSteiner B → ∀ k : Fin m → ℕ,
        PartSizes α ((n-1)/2) (steinerOK n) k → ∃ c, Partition (steiner B) k c) := by sorry

theorem dense_existence (α : ℝ) (ha : 0 < α) (hu : α < 1/2) :
    ∃ n₀ : ℕ, 9 ≤ n₀ ∧ ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : ℕ,
        Dense α n k → latinOK n k → ∃ s, Plex (latin L) k s) ∧
      (∀ B : System n, IsSteiner B → ∀ k : ℕ,
        Dense α ((n-1)/2) k → steinerOK n k → ∃ s, Plex (steiner B) k s) := by sorry

theorem odd_split : ∃ n₀ : ℕ, ∀ n ≥ n₀, Odd n → ∀ L : Square n, IsLatin L →
    ∃ s, Plex (latin L) ((n-1)/2) s ∧ Plex (latin L) ((n+1)/2) (univ \ s) := by sorry

end ProperPlex

namespace ProperPlex

open Finset

/-- All four permitted nonzero integer weights. -/
abbrev FlowValue := ↥({-2, -1, 1, 2} : Finset ℤ)

/-- The sum is taken once over every block containing the given point. -/
def IsFlow {n : ℕ} (B : System n) (f : B → FlowValue) : Prop :=
  ∀ v : Fin n, (∑ e : B with v ∈ e.val, (f e).val) = 0

instance {n : ℕ} (B : System n) : DecidablePred (IsFlow B) := fun f => by
  unfold IsFlow
  infer_instance

def flowCount {n : ℕ} (B : System n) : ℕ :=
  (univ.filter (IsFlow B)).card

/-- Existence and the entropy per block, uniformly over all triple systems. -/
def ZeroSumFlows : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 37 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ B : System n, IsSteiner B →
    (∃ f, IsFlow B f) ∧
    Real.exp ((Real.log 4 - ε) * B.card) ≤ (flowCount B : ℝ) ∧ flowCount B ≤ 4 ^ B.card

end ProperPlex

namespace ProperPlex

/-- Corollary 1.4. Existence and enumeration of zero-sum 3-flows. -/
theorem zero_sum_flows : ZeroSumFlows := by sorry

end ProperPlex
