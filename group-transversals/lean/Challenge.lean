module

public import Mathlib

/-!
# Partitions of group tables into transversals: the statements to read

This file imports only Mathlib. The two `sorry` are intentional: these are the statements to be proved. They are proved
under the same names, `Groups.main` and `Groups.upper`, in the folder `Groups/`, imported by `Solution.lean`, with the same
definitions. The main statement is `TheoremMain`, at the end.
-/

@[expose] public section

namespace Groups

variable {α : Type}

/-- `T` contains exactly one cell of each row, of each column and of each symbol. -/
def IsTransversal (L : α → α → α) (T : Set (α × α)) : Prop :=
  (∀ x, ∃! c, c ∈ T ∧ c.1 = x) ∧ (∀ y, ∃! c, c ∈ T ∧ c.2 = y) ∧ ∀ s, ∃! c, c ∈ T ∧ L c.1 c.2 = s

/-- `P` is a partition of the cells into transversals, without order. -/
def IsDecomposition (L : α → α → α) (P : Set (Set (α × α))) : Prop :=
  (∀ T ∈ P, IsTransversal L T) ∧ ∀ c, ∃! T, T ∈ P ∧ c ∈ T

/-- `D(L)`: the number of partitions of the table into transversals. -/
noncomputable def numDecomp (L : α → α → α) : ℕ := Nat.card {P : Set (Set (α × α)) // IsDecomposition L P}

/-- The number of partitions into numbered transversals: the class of each cell. (For `n ≥ 1` it is `n! D(L)`: compare
`UpperCor.count`. It is not used.) -/
noncomputable def numNumbered (L : α → α → α) : ℕ :=
  Nat.card {f : α × α → Fin (Nat.card α) // ∀ i, IsTransversal L {c | f c = i}}

/-- `log D(L) = n² (log n - 3) + O(n^(2 - c))` for a table of order `n`, with the constants `c` and `C`. -/
def Estimate (c C : ℝ) (L : α → α → α) : Prop :=
  |Real.log (numDecomp L) - (Nat.card α : ℝ) ^ 2 * (Real.log (Nat.card α) - 3)| ≤ C * (Nat.card α : ℝ) ^ (2 - c)

/-- **Cyclic groups of odd order.** -/
def TheoremCyclic : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, Odd n → Estimate c C fun x y : ZMod n => x + y

/-- **Finite abelian groups** whose elements have sum zero. -/
def TheoremAbelian : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G], n₀ ≤ Fintype.card G →
    ∑ g : G, g = 0 → Estimate c C fun x y : G => x + y

/-- **Finite groups** whose elements have a trivial product in the abelianization. -/
def TheoremGroup : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (G : Type) [Group G] [Fintype G], n₀ ≤ Fintype.card G →
    ∏ g : G, Abelianization.of g = 1 → Estimate c C fun x y : G => x * y

/-- The other finite groups have no transversal. -/
def TheoremObstruction : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ∏ g : G, Abelianization.of g ≠ 1 →
    ∀ T : Set (G × G), ¬IsTransversal (fun x y => x * y) T

/-- The upper bound holds for every Latin square of positive order. (The empty table has two partitions: `∅` and `{∅}`.) -/
def TheoremUpper : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (α : Type) [Fintype α] [Nonempty α] (L : α → α → α), (∀ x, Function.Bijective (L x)) →
    (∀ y, Function.Bijective fun x => L x y) → 0 < numDecomp L →
      Real.log (numDecomp L) ≤
        (Fintype.card α : ℝ) ^ 2 * (Real.log (Fintype.card α) - 3) + C * (Fintype.card α : ℝ) ^ (2 - c)

/-! ## Completion: classes with prescribed gaps -/

/-- A name is a row `(0, x)`, a column `(1, y)` or a symbol `(2, s)`. -/
abbrev Name (α : Type) := Fin 3 × α

/-- The row, the column and the symbol of a cell. -/
def nm (L : α → α → α) (c : α × α) : Fin 3 → α := ![c.1, c.2, L c.1 c.2]

variable {ι : Type}

/-- `f` gives an index to each cell of `E`. The cells of index `i` cover each name outside `U i` exactly once, and no name of
`U i`. -/
def IsCompletion (L : α → α → α) (E : Finset (α × α)) (U : ι → Finset (Name α)) (f : E → ι) : Prop :=
  ∀ i v, (v ∉ U i → ∃! c : E, f c = i ∧ nm L c v.1 = v.2) ∧ (v ∈ U i → ∀ c : E, f c = i → nm L c v.1 ≠ v.2)

noncomputable def numCompletions (L : α → α → α) (E : Finset (α × α)) (U : ι → Finset (Name α)) : ℕ :=
  Nat.card {f : E → ι // IsCompletion L E U f}

/-- The necessary conditions on the numbers. There are `n` indices. Each name belongs to as many sets `U i` as there are cells
outside `E` which contain it, and to at most `K`. Each `U i` has as many rows as columns and as symbols, at most `K`. -/
structure Gaps [Fintype α] [Fintype ι] (K : ℕ) (L : α → α → α) (E : Finset (α × α)) (U : ι → Finset (Name α)) : Prop where
  card : Fintype.card ι = Fintype.card α
  name : ∀ v : Name α, Nat.card {c : α × α // c ∉ E ∧ nm L c v.1 = v.2} = Nat.card {i // v ∈ U i}
  name_le : ∀ v : Name α, Nat.card {i // v ∈ U i} ≤ K
  kind : ∀ i k, ((U i).filter fun v => v.1 = k).card = ((U i).filter fun v => v.1 = 0).card
  kind_le : ∀ i, ((U i).filter fun v => v.1 = 0).card ≤ K

/-- In an abelian group: (sum of the rows of `U`) + (sum of its columns) = (sum of its symbols) + (sum of all elements). -/
def SumBalanced {G : Type} [AddCommGroup G] [Fintype G] (U : Finset (Name G)) : Prop :=
  ∑ v ∈ U.filter (fun v => v.1 = 0), v.2 + ∑ v ∈ U.filter (fun v => v.1 = 1), v.2 =
    ∑ v ∈ U.filter (fun v => v.1 = 2), v.2 + ∑ g : G, g

/-- The same in the abelianization of a group. -/
def ProdBalanced {G : Type} [Group G] [Fintype G] (U : Finset (Name G)) : Prop :=
  (∏ v ∈ U.filter (fun v => v.1 = 0), Abelianization.of v.2) * ∏ v ∈ U.filter (fun v => v.1 = 1), Abelianization.of v.2 =
    (∏ v ∈ U.filter (fun v => v.1 = 2), Abelianization.of v.2) * ∏ g : G, Abelianization.of g

/-- `log N = n² (log n - 3) + O(n^(2 - c))`. -/
def EstimateN (c C : ℝ) (n N : ℕ) : Prop := |Real.log N - (n : ℝ) ^ 2 * (Real.log n - 3)| ≤ C * (n : ℝ) ^ (2 - c)

/-- **Completion, abelian groups.** The exponent `c` does not depend on `K`. -/
def TheoremCompletionAbelian : Prop :=
  ∃ c > (0 : ℝ), ∀ K : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] (ι : Type) [Fintype ι]
    (E : Finset (G × G)) (U : ι → Finset (Name G)), n₀ ≤ Fintype.card G → Gaps K (fun x y : G => x + y) E U →
      (∀ i, SumBalanced (U i)) → EstimateN c C (Fintype.card G) (numCompletions (fun x y : G => x + y) E U)

/-- **Completion, all finite groups.** -/
def TheoremCompletion : Prop :=
  ∃ c > (0 : ℝ), ∀ K : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (G : Type) [Group G] [Fintype G] (ι : Type) [Fintype ι]
    (E : Finset (G × G)) (U : ι → Finset (Name G)), n₀ ≤ Fintype.card G → Gaps K (fun x y : G => x * y) E U →
      (∀ i, ProdBalanced (U i)) → EstimateN c C (Fintype.card G) (numCompletions (fun x y : G => x * y) E U)

/-- The condition on the products is necessary. -/
def TheoremBalance : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (ι : Type) (E : Finset (G × G)) (U : ι → Finset (Name G)) (f : E → ι),
    IsCompletion (fun x y : G => x * y) E U f → ∀ i, ProdBalanced (U i)

/-! ## The chromatic number -/

/-- Two different cells are adjacent if they have the same row, the same column or the same symbol. -/
def latinGraph (L : α → α → α) : SimpleGraph (α × α) where
  Adj c d := c ≠ d ∧ ∃ k, nm L c k = nm L d k
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ e => e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The smallest number of partial transversals which cover the table of a large group: `n` or `n + 2`. -/
def TheoremChromatic : Prop :=
  ∃ n₀ : ℕ, ∀ (G : Type) [Group G] [Fintype G], n₀ ≤ Fintype.card G →
    (∏ g : G, Abelianization.of g = 1 → (latinGraph fun x y : G => x * y).chromaticNumber = Fintype.card G) ∧
    (∏ g : G, Abelianization.of g ≠ 1 → (latinGraph fun x y : G => x * y).chromaticNumber = Fintype.card G + 2)

end Groups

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

/-- The main theorem: completion, transversals, prescribed cells, chromatic number. -/
theorem main : TheoremMain := by
  sorry

/-- The upper bound, for every Latin square. -/
theorem upper : TheoremUpper := by
  sorry

end Groups
