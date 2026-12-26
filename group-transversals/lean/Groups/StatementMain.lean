module

public import Groups.Statement

/-!
# Statement: the main theorem

With `Statement.lean`, this is the file to read. It only states: `TheoremMain` is proved in `AssemblyGroup.lean`.

* `IsPartial L T`: the set `T` of cells is a partial transversal.
* `numPrescribed L F`: the number of partitions of the table into transversals, indexed by `ι`, such that the class `i` contains the
  prescribed cells `F i`.
* `numPartial L m`: the number of partitions of the table into `m` partial transversals, not empty and without order.
-/

@[expose] public section

namespace Groups

variable {α ι : Type}

/-- A partial transversal: no two cells of `T` have the same row, the same column or the same symbol. -/
def IsPartial (L : α → α → α) (T : Set (α × α)) : Prop :=
  ∀ c ∈ T, ∀ d ∈ T, c ≠ d → c.1 ≠ d.1 ∧ c.2 ≠ d.2 ∧ L c.1 c.2 ≠ L d.1 d.2

/-- The number of partitions of the table into transversals, numbered by `ι`, such that the class `i` contains `F i`. -/
noncomputable def numPrescribed (L : α → α → α) (F : ι → Finset (α × α)) : ℕ :=
  Nat.card {f : α × α → ι // (∀ i, IsTransversal L {c | f c = i}) ∧ ∀ i, ∀ c ∈ F i, f c = i}

/-- `P` is a partition of the table into `m` partial transversals, which are not empty and not numbered. -/
def IsPartialDecomposition (L : α → α → α) (m : ℕ) (P : Set (Set (α × α))) : Prop :=
  Nat.card P = m ∧ (∀ T ∈ P, T.Nonempty ∧ IsPartial L T) ∧ ∀ c, ∃! T, T ∈ P ∧ c ∈ T

noncomputable def numPartial (L : α → α → α) (m : ℕ) : ℕ := Nat.card {P : Set (Set (α × α)) // IsPartialDecomposition L m P}

/-- The conditions on prescribed cells: disjoint partial transversals `F i` with at most `K` cells, such that each name (row, column or
symbol) belongs to at most `K` of the prescribed cells. -/
structure Prescribed [Fintype α] [Fintype ι] (K : ℕ) (L : α → α → α) (F : ι → Finset (α × α)) : Prop where
  card : Fintype.card ι = Fintype.card α
  partial_ : ∀ i, IsPartial L (F i : Set (α × α))
  disj : ∀ i j, i ≠ j → Disjoint (F i) (F j)
  size : ∀ i, (F i).card ≤ K
  name_le : ∀ v : Name α, Nat.card {c : α × α // (∃ i, c ∈ F i) ∧ nm L c v.1 = v.2} ≤ K

/-- **Main theorem.** There is `c > 0` such that the following holds for the table of every group `G` of order `n`.
1. *Completion.* Let `E` be a set of cells and `U i` sets of names with the numerical conditions `Gaps K`, and `n ≥ n₀ K`. The cells of
`E` can be distributed over the `n` classes, such that the class `i` covers each name outside `U i` exactly once and no name of `U i`,
if and only if each `U i` is balanced in the abelianization. Then the number of these distributions is
`exp (n² (log n - 3 + O(n^(-c))))`.
2. *Transversals.* For `n ≥ n₀` the table has a partition into transversals if and only if the product of all elements is trivial in
the abelianization. Then the number of these partitions is `exp (n² (log n - 3 + O(n^(-c))))`.
3. *Prescribed cells.* In this case, and for `n ≥ n₀ K`, prescribed cells `F i` with the conditions `Prescribed K` can be extended
to a partition into transversals, in `exp (n² (log n - 3 + O(n^(-c))))` ways.
4. *Chromatic number.* For `n ≥ n₀` the least number of partial transversals into which the table can be partitioned is `n` if the
product of all elements is trivial in the abelianization, and `n + 2` otherwise. In both cases the number of partitions into this
number of partial transversals is `exp (n² (log n - 3 + O(n^(-c))))`. -/
def TheoremMain : Prop :=
  ∃ c > (0 : ℝ),
    (∀ K : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (G : Type) [Group G] [Fintype G] (ι : Type) [Fintype ι]
      (E : Finset (G × G)) (U : ι → Finset (Name G)), n₀ ≤ Fintype.card G → Gaps K (fun x y : G => x * y) E U →
        (0 < numCompletions (fun x y : G => x * y) E U ↔ ∀ i, ProdBalanced (U i)) ∧
        ((∀ i, ProdBalanced (U i)) → EstimateN c C (Fintype.card G) (numCompletions (fun x y : G => x * y) E U))) ∧
    (∃ C : ℝ, ∃ n₀ : ℕ, ∀ (G : Type) [Group G] [Fintype G], n₀ ≤ Fintype.card G →
      (0 < numDecomp (fun x y : G => x * y) ↔ ∏ g : G, Abelianization.of g = 1) ∧
      (∏ g : G, Abelianization.of g = 1 → Estimate c C fun x y : G => x * y)) ∧
    (∀ K : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (G : Type) [Group G] [Fintype G] (ι : Type) [Fintype ι] (F : ι → Finset (G × G)),
      n₀ ≤ Fintype.card G → ∏ g : G, Abelianization.of g = 1 → Prescribed K (fun x y : G => x * y) F →
        0 < numPrescribed (fun x y : G => x * y) F ∧
        EstimateN c C (Fintype.card G) (numPrescribed (fun x y : G => x * y) F)) ∧
    (∃ C : ℝ, ∃ n₀ : ℕ, ∀ (G : Type) [Group G] [Fintype G], n₀ ≤ Fintype.card G →
      (∏ g : G, Abelianization.of g = 1 → (latinGraph fun x y : G => x * y).chromaticNumber = Fintype.card G ∧
        EstimateN c C (Fintype.card G) (numPartial (fun x y : G => x * y) (Fintype.card G))) ∧
      (∏ g : G, Abelianization.of g ≠ 1 → (latinGraph fun x y : G => x * y).chromaticNumber = ((Fintype.card G + 2 : ℕ) : ℕ∞) ∧
        EstimateN c C (Fintype.card G) (numPartial (fun x y : G => x * y) (Fintype.card G + 2))))

end Groups
