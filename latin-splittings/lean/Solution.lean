module

public import Mathlib
public import Splitting.Explicit

/-!
# Proofs of the statements in `Challenge.lean`

The definitions are those of `Challenge.lean`. The theorems are deduced from
`Splitting.ordered_splittings_all`, `Splitting.four_quarters_all`,
`Splitting.four_quarters_explicit` and `Splitting.cyclic_eight`.
-/

@[expose] public section

namespace LatinSplittings

open Finset

/-! ## Latin squares and Steiner triple systems -/

/-- An array with rows, columns and symbols in `Fin n`. The entry in row x and column y is `L x y`. -/
abbrev Square (n : ℕ) := Fin n → Fin n → Fin n

/-- Each symbol occurs once in each row and once in each column. -/
def IsLatin {n : ℕ} (L : Square n) : Prop :=
  (∀ x, Function.Bijective (L x)) ∧ (∀ y, Function.Bijective fun x => L x y)

/-- A family of blocks on n points. -/
abbrev System (n : ℕ) := Finset (Finset (Fin n))

/-- Each block has three points, and two distinct points lie in exactly one block. -/
def IsSteiner {n : ℕ} (B : System n) : Prop :=
  (∀ e ∈ B, e.card = 3) ∧
  ∀ a b : Fin n, a ≠ b → (B.filter fun e => a ∈ e ∧ b ∈ e).card = 1

/-! ## Partitions into plexes

A letter is a row, a column or a symbol of a square, or a point of a system. An incidence
function A gives the set of letters of each cell. -/

/-- The three letters of a cell. The first coordinate 0, 1, 2 stands for rows, columns and
symbols. -/
def latin {n : ℕ} (L : Square n) (e : Fin n × Fin n) : Finset (Fin 3 × Fin n) :=
  {(0, e.1), (1, e.2), (2, L e.1 e.2)}

/-- The cells of a system are its blocks. -/
def steiner {n : ℕ} (B : System n) (e : B) : Finset (Fin n) := e.val

section Partitions
variable {V E : Type} [DecidableEq V] [Fintype E] {m : ℕ}

/-- The colouring c gives an ordered partition of all cells into a `k 0`-plex, a `k 1`-plex
and so on: each letter lies in exactly `k i` cells of colour i. -/
def IsPartition (A : E → Finset V) (k : Fin m → ℕ) (c : E → Fin m) : Prop :=
  ∀ i v, (univ.filter fun e => c e = i ∧ v ∈ A e).card = k i

/-- The number of ordered partitions. Parts of equal size are distinguished by their colours. -/
noncomputable def number (A : E → Finset V) (k : Fin m → ℕ) : ℕ :=
  Nat.card {c : E → Fin m // IsPartition A k c}

end Partitions

/-- The entropy of the proportions `k i / ρ`, with the natural logarithm. -/
noncomputable def entropy {m : ℕ} (ρ : ℕ) (k : Fin m → ℕ) : ℝ :=
  -∑ i, ((k i : ℝ) / ρ) * Real.log ((k i : ℝ) / ρ)

/-! ## The definitions of the library -/

theorem isPartition_iff {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {m : ℕ}
    {A : E → Finset V} {k : Fin m → ℕ} {c : E → Fin m} :
    IsPartition A k c ↔ ProperPlex.Partition A k c := by
  simp only [IsPartition, ProperPlex.Partition, ProperPlex.Plex, ProperPlex.degree, filter_filter]

theorem number_eq {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {m : ℕ}
    (A : E → Finset V) (k : Fin m → ℕ) : number A k = ProperPlex.partitionCount A k := by
  rw [number, Nat.card_congr (Equiv.subtypeEquivRight fun c => isPartition_iff),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-! ## Results -/

/-- Theorem 1.2. Fix a lower bound α for the proportions, the number m of parts and ε. All
orders from some n₀ on have the following property, for every object and all sizes at once.

* A Latin square of order n has an ordered partition into plexes of sizes `k i` if these sizes
  are at least αn, have sum n, and are all even if n is even.
* A Steiner triple system of order n has one if the sizes are at least α(n - 1)/2, have sum
  (n - 1)/2, and 3 divides `k i * n` for each i.

In both cases the number of ordered partitions is exp((H ± ε)N), where H is the entropy and N
the number of cells or blocks. -/
theorem ordered_splittings (α : ℝ) (hα : 0 < α) (m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ L : Square n, IsLatin L → ∀ k : Fin m → ℕ,
        (∑ i, k i) = n → (∀ i, α * n ≤ (k i : ℝ)) → (∀ i, Odd n ∨ Even (k i)) →
          (∃ c, IsPartition (latin L) k c) ∧
          Real.exp ((entropy n k - ε) * n ^ 2) ≤ (number (latin L) k : ℝ) ∧
          (number (latin L) k : ℝ) ≤ Real.exp ((entropy n k + ε) * n ^ 2)) ∧
      (∀ B : System n, IsSteiner B → ∀ k : Fin m → ℕ,
        (∑ i, k i) = (n - 1) / 2 → (∀ i, α * ((n - 1) / 2 : ℕ) ≤ (k i : ℝ)) →
          (∀ i, 3 ∣ k i * n) →
          (∃ c, IsPartition (steiner B) k c) ∧
          Real.exp ((entropy ((n - 1) / 2) k - ε) * B.card) ≤ (number (steiner B) k : ℝ) ∧
          (number (steiner B) k : ℝ) ≤ Real.exp ((entropy ((n - 1) / 2) k + ε) * B.card)) := by
  obtain ⟨n₀, _, h⟩ := Splitting.ordered_splittings_all α hα m hm ε hε
  refine ⟨n₀, fun n hn => ⟨fun L hL k hs hk ho => ?_, fun B hB k hs hk ho => ?_⟩⟩
  · obtain ⟨⟨c, hc⟩, h₁, h₂⟩ := (h n hn).1 L hL k ⟨hs, fun i => ⟨hk i, ho i⟩⟩
    have hN : ((Fintype.card (Fin n × Fin n) : ℕ) : ℝ) = (n : ℝ) ^ 2 := by simp [sq]
    rw [hN] at h₁ h₂
    rw [number_eq]
    exact ⟨⟨c, isPartition_iff.2 hc⟩, h₁, h₂⟩
  · obtain ⟨⟨c, hc⟩, h₁, h₂⟩ := (h n hn).2 B hB k ⟨hs, fun i => ⟨hk i, ho i⟩⟩
    rw [Fintype.card_coe] at h₁ h₂
    rw [number_eq]
    exact ⟨⟨c, isPartition_iff.2 hc⟩, h₁, h₂⟩

/-- Corollary 1.1. Every large Latin square of order divisible by 8 splits into four plexes of
size n / 4. -/
theorem four_quarters : ∃ n₀ : ℕ, ∀ n ≥ n₀, 8 ∣ n → ∀ L : Square n, IsLatin L →
    ∃ c : Fin n × Fin n → Fin 4, IsPartition (latin L) (fun _ => n / 4) c := by
  obtain ⟨n₀, h⟩ := Splitting.four_quarters_all
  refine ⟨n₀, fun n hn hd L hL => ?_⟩
  obtain ⟨c, hc⟩ := h n hn hd L hL
  exact ⟨c, isPartition_iff.2 hc⟩

/-- Corollary 1.1 with no auxiliary definition. The cells of a Latin square L have four colours,
and each colour occurs n / 4 times in each row, in each column and on each symbol. -/
theorem four_quarters_explicit : ∃ n₀ : ℕ, ∀ n ≥ n₀, 8 ∣ n → ∀ L : Fin n → Fin n → Fin n,
    (∀ x, Function.Bijective (L x)) → (∀ y, Function.Bijective fun x => L x y) →
    ∃ c : Fin n → Fin n → Fin 4, ∀ i : Fin 4,
      (∀ x, (univ.filter fun y => c x y = i).card = n / 4) ∧
      (∀ y, (univ.filter fun x => c x y = i).card = n / 4) ∧
      ∀ s, (univ.filter fun e : Fin n × Fin n => L e.1 e.2 = s ∧ c e.1 e.2 = i).card = n / 4 :=
  Splitting.four_quarters_explicit

/-- The colouring printed in the introduction of the paper, with 0, 1, 2, 3 for a, b, c, d. -/
def colours : Fin 8 → Fin 8 → Fin 4 :=
  ![![3, 0, 1, 2, 0, 2, 3, 1], ![1, 3, 0, 0, 2, 2, 3, 1], ![0, 2, 1, 1, 3, 3, 0, 2],
    ![0, 3, 3, 1, 0, 1, 2, 2], ![2, 1, 2, 0, 3, 0, 1, 3], ![3, 0, 2, 2, 1, 0, 1, 3],
    ![1, 1, 0, 3, 2, 3, 2, 0], ![2, 2, 3, 3, 1, 1, 0, 0]]

/-- The colouring splits the addition table modulo 8 into four plexes of size two. -/
theorem cyclic_eight :
    IsPartition (latin fun x y : Fin 8 => x + y) (fun _ => 2) fun e => colours e.1 e.2 :=
  isPartition_iff.2 Splitting.cyclic_eight

end LatinSplittings
