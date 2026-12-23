module

public import Mathlib

/-!
# Prescribing the arc marginals of a random Hamilton cycle

This file states the results with Mathlib only. It is the file to read. The proofs are in `Solution.lean`.

A square matrix `W` with non-negative entries whose rows and columns all sum to one (doubly stochastic) is an average of
permutation matrices. The main result gives conditions under which it is an average of permutation matrices with a single
cycle: there is a random Hamiltonian circuit which uses each arc `x → y` with probability exactly `W x y`.

The conditions are collected in `Admissible a B D nn n W`: zero diagonal; at most `exp (n ^ D)` points; non-zero entries at
least `n ^ (-D)`; at most `n ^ D` cyclic classes of equal size, each block having spectral gap at least `n ^ (-B)`
(written as a Poincaré inequality); and operator norm at most `n ^ (-a)` for every submatrix with at most `n ^ C` rows and
columns, once `n ≥ nn C`. The number `n` is a parameter of these hypotheses, not the number of points.

Six statements are proved, without any further hypothesis:

* `theorem_holds`: the realization theorem, with exact arc marginals;
* `countingTheorem`: the support of an admissible `W` on `N` points contains at least `exp (-∑ W log W - N - o(N))`
  oriented Hamiltonian circuits;
* `hypercubeCorollary_holds`: for large `n`, a random oriented Hamiltonian cycle of the hypercube `Q_n` using every
  oriented edge with probability exactly `1 / n`;
* `cubeLowerBound`: `Q_n` has at least `((1 - ε) n / e) ^ (2 ^ n)` Hamiltonian cycles for large `n`;
* `productCriterion`: which Cartesian products of many connected graphs of bounded order are Hamiltonian;
* `directedProductCriterion`: the same for strongly connected digraphs, in terms of the periods of the factors.

All six are asymptotic: no explicit value of the thresholds is given, and nothing is said below them.
-/

@[expose] public section

namespace Statement

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `W` is admissible at rank `n` (parameters `a`, `B`, `D`, threshold function `nn`). -/
structure Admissible (a B D : ℝ) (nn : ℕ → ℕ) (n : ℕ) (W : V → V → ℝ) : Prop where
  /-- doubly stochastic, zero diagonal -/
  nonneg : ∀ x y, 0 ≤ W x y
  row : ∀ x, ∑ y, W x y = 1
  col : ∀ y, ∑ x, W x y = 1
  diag : ∀ x, W x x = 0
  /-- at most `exp (n ^ D)` vertices -/
  size : Real.log (Fintype.card V) ≤ (n : ℝ) ^ D
  /-- nonzero entries are at least `n ^ (-D)` -/
  floor : ∀ x y, W x y ≠ 0 → (n : ℝ) ^ (-D) ≤ W x y
  /-- `r ≤ n ^ D` cyclic classes of equal size, each block having spectral gap `≥ n ^ (-B)` -/
  classes : ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ (n : ℝ) ^ D ∧ ∃ cls : V → ZMod r,
    (∀ i j, (univ.filter fun x => cls x = i).card = (univ.filter fun x => cls x = j).card) ∧
    (∀ x y, W x y ≠ 0 → cls y = cls x + 1) ∧
    ∀ (i : ZMod r) (f g : V → ℝ), ∃ m : ℝ,
      (n : ℝ) ^ (-B) * (∑ x ∈ univ.filter (fun x => cls x = i), (f x - m) ^ 2 +
          ∑ y ∈ univ.filter (fun y => cls y = i + 1), (g y - m) ^ 2) ≤
        ∑ x ∈ univ.filter (fun x => cls x = i), ∑ y ∈ univ.filter (fun y => cls y = i + 1),
          W x y * (f x - g y) ^ 2
  /-- every submatrix on `≤ n ^ C` rows and columns has operator norm `≤ n ^ (-a)`, once `n ≥ nn C` -/
  localNorm : ∀ C : ℕ, nn C ≤ n → ∀ S T : Finset V,
    (S.card : ℝ) ≤ (n : ℝ) ^ C → (T.card : ℝ) ≤ (n : ℝ) ^ C → ∀ f g : V → ℝ,
      (∑ x ∈ S, ∑ y ∈ T, W x y * f x * g y) ^ 2 ≤
        ((n : ℝ) ^ (-a)) ^ 2 * (∑ x ∈ S, f x ^ 2) * ∑ y ∈ T, g y ^ 2

/-- `ν` is a probability law on permutations of `V` consisting of a single orbit (oriented Hamiltonian
circuits) using only arcs `x → y` with `W x y ≠ 0`, and the arc `x → y` is used with probability `W x y`. -/
def IsRealization (W : V → V → ℝ) (ν : Equiv.Perm V → ℝ) : Prop :=
  (∀ σ, 0 ≤ ν σ) ∧ ∑ σ, ν σ = 1 ∧
  (∀ σ, ν σ ≠ 0 → (∀ x y, σ.SameCycle x y) ∧ ∀ x, W x (σ x) ≠ 0) ∧
  ∀ x y, ∑ σ ∈ univ.filter (fun σ : Equiv.Perm V => σ x = y), ν σ = W x y

/-- Minimal form of the realization theorem: exact arc marginals. -/
def Theorem : Prop :=
  ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℝ),
      Admissible a B D nn n W → ∃ ν : Equiv.Perm V → ℝ, IsRealization W ν

/-- Concrete corollary: for large `n` there is a law on the oriented Hamiltonian cycles of the hypercube
`Q_n` in which every oriented edge appears with probability exactly `1 / n`. -/
def HypercubeCorollary : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ ν : Equiv.Perm (Fin n → Bool) → ℝ,
    (∀ σ, 0 ≤ ν σ) ∧ ∑ σ, ν σ = 1 ∧
    (∀ σ, ν σ ≠ 0 → (∀ x y, σ.SameCycle x y) ∧ ∀ x, hammingDist x (σ x) = 1) ∧
    ∀ x y, hammingDist x y = 1 →
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n → Bool) => σ x = y), ν σ = (n : ℝ)⁻¹

/-- Number of Hamiltonian circuits: for an admissible matrix `W` on `N` vertices, the permutations with a single
orbit using only arcs with `W x y ≠ 0` are at least `exp (-∑ W log W - N - o(N))`. -/
def CountingTheorem : Prop :=
  ∀ a B D : ℝ, 0 < a → a < 1 → 1 ≤ B → 1 ≤ D → ∀ nn : ℕ → ℕ, ∃ n₀ : ℕ, ∃ ε : ℕ → ℝ,
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ n ≥ n₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℝ), Admissible a B D nn n W →
      ∀ S : Finset (Equiv.Perm V), (∀ σ, (∀ x y, σ.SameCycle x y) → (∀ x, W x (σ x) ≠ 0) → σ ∈ S) →
        Real.exp ((∑ x, ∑ y, Real.negMulLog (W x y)) - Fintype.card V - ε n * Fintype.card V) ≤ (S.card : ℝ)

/-! ## The hypercube -/

/-- The hypercube `Q_n`: two words are adjacent iff they differ in exactly one coordinate. -/
def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun _ h => by simp at h⟩

instance (n : ℕ) : DecidableRel (cube n).Adj := fun x y =>
  inferInstanceAs (Decidable (hammingDist x y = 1))

/-- Edge sets of the Hamiltonian cycles of `G` (unoriented, no base point). -/
def hamCycleEdgeSets {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Set (Finset (Sym2 V)) :=
  {E | ∃ a : V, ∃ p : G.Walk a a, p.IsHamiltonianCycle ∧ p.edges.toFinset = E}

/-- `H n`: the number of Hamiltonian cycles of `Q_n`. -/
noncomputable def H (n : ℕ) : ℕ := (hamCycleEdgeSets (cube n)).ncard

/-- For every `0 < ε < 1` and all large `n`, `H n ≥ ((1 - ε) n / e) ^ (2 ^ n)`.
The restriction `ε < 1` is needed: the exponent is even. -/
def CubeLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ((1 - ε) * n / Real.exp 1) ^ 2 ^ n ≤ (H n : ℝ)

/-! ## Products -/

/-- Cartesian product of a family of graphs. -/
def product {n : ℕ} {α : Fin n → Type} (G : ∀ i, SimpleGraph (α i)) : SimpleGraph (∀ i, α i) where
  Adj x y := ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → y j = x j
  symm := ⟨fun _ _ ⟨i, a, r⟩ => ⟨i, a.symm, fun j hj => (r j hj).symm⟩⟩
  loopless := ⟨fun x ⟨i, a, _⟩ => (G i).irrefl a⟩

/-- For `n` large in terms of `b`, a product of `n` connected graphs of order in `[2, b]` is
Hamiltonian unless every factor has a proper 2-colouring with classes of different sizes. -/
def ProductCriterion : Prop :=
  ∀ b : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α : Fin n → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (G : ∀ i, SimpleGraph (α i)),
      (∀ i, 2 ≤ Fintype.card (α i)) → (∀ i, Fintype.card (α i) ≤ b) → (∀ i, (G i).Connected) →
      ((product G).IsHamiltonian ↔
        ¬ ∀ i, ∃ c : (G i).Coloring Bool,
          (univ.filter fun v => c v = true).card ≠ (univ.filter fun v => c v = false).card)

/-! ## Directed products -/

/-- `Walk R k a b`: there is a walk of length `k` from `a` to `b` in the digraph `R`. -/
def Walk {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ c, R a c ∧ Walk R k c b

/-- For `n` large in terms of `b`, a Cartesian product of `n` strongly connected loopless digraphs of order in
`[2, b]` has a Hamiltonian circuit if and only if its classes, modulo the gcd of the periods, all have the same
size. Here `p i` is the period of the factor `i` and `h i` is a map to `ZMod (p i)` increasing by one along arcs. -/
def DirectedProductCriterion : Prop :=
  ∀ b : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (α : Fin n → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (F : ∀ i, α i → α i → Prop) (p : Fin n → ℕ) (h : ∀ i, α i → ZMod (p i)),
      (∀ i, 2 ≤ Fintype.card (α i)) → (∀ i, Fintype.card (α i) ≤ b) → (∀ i a, ¬ F i a a) →
      -- strongly connected
      (∀ i a a', ∃ k, Walk (F i) k a a') →
      -- `p i` divides the length of every closed walk, and is the largest such number
      (∀ i a k, Walk (F i) k a a → p i ∣ k) →
      (∀ i d, (∀ a k, Walk (F i) k a a → d ∣ k) → d ∣ p i) →
      -- class maps
      (∀ i a a', F i a a' → h i a' = h i a + 1) →
      ((∃ σ : Equiv.Perm (∀ i, α i), (∀ x y, σ.SameCycle x y) ∧
          ∀ x, ∃ i, F i (x i) (σ x i) ∧ ∀ j, j ≠ i → σ x j = x j) ↔
        ∀ k k' : ZMod (univ.gcd p),
          (univ.filter fun x : ∀ i, α i =>
            ∑ i, ZMod.castHom (Finset.gcd_dvd (mem_univ i)) (ZMod (univ.gcd p)) (h i (x i)) = k).card =
          (univ.filter fun x : ∀ i, α i =>
            ∑ i, ZMod.castHom (Finset.gcd_dvd (mem_univ i)) (ZMod (univ.gcd p)) (h i (x i)) = k').card)

/-! ## The statements to be proved -/

/-- Realization theorem: an admissible doubly stochastic matrix, at a large enough rank, is the matrix of arc marginals
of a random Hamiltonian circuit of its support. -/
theorem theorem_holds : Theorem := by
  sorry

/-- The number of Hamiltonian circuits in the support of an admissible matrix on `N` points is at least
`exp (-∑ W log W - N - o(N))`. -/
theorem countingTheorem : CountingTheorem := by
  sorry

/-- For large `n` there is a random oriented Hamiltonian cycle of `Q_n` using every oriented edge with probability
`1 / n`. -/
theorem hypercubeCorollary_holds : HypercubeCorollary := by
  sorry

/-- For every `0 < ε < 1` and all large `n`, `Q_n` has at least `((1 - ε) n / e) ^ (2 ^ n)` Hamiltonian cycles. -/
theorem cubeLowerBound : CubeLowerBound := by
  sorry

/-- Hamiltonicity of Cartesian products of many connected graphs of bounded order. -/
theorem productCriterion : ProductCriterion := by
  sorry

/-- Hamiltonicity of Cartesian products of many strongly connected digraphs of bounded order. -/
theorem directedProductCriterion : DirectedProductCriterion := by
  sorry

end Statement
