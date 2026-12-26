module

public import Mathlib

/-!
# Statement: resolutions of projective and affine spaces, and zero-sum triples with prescribed gaps

This file uses Mathlib only. It only states: a `def Theorem... : Prop` is NOT a proof; the proofs are in the other files of
this folder.

* `IsResolution V E P`: `P` is a partition of the set `E` of blocks into classes, such that in each class every point of `V` lies
  on exactly one block. The classes are not numbered.
* `pgLines m`: the lines of `PG(m-1, 2)`; the points are the non-zero vectors of `𝔽₂^m`, the lines the triples of different points
  with sum zero. `agLines d`: the lines of `AG(d, 3)`; the points are the vectors of `𝔽₃^d`.
* `ZeroSumSystem K V E`: `E` is a set of triples of different elements of `V ⊆ W` with sum zero in the finite abelian group `W`;
  `V` contains all elements of `W` except for at most `K`; every point of `V` lies on almost all possible triples; `W` has at most
  `K` elements `w` with `2 w = 0`, or `2 w = 0` for all `w` (that is, `W` is a vector space over `𝔽₂`).
* `IsFamily E S f`: the blocks are distributed over numbered classes; the class `i` covers each point of `S i` exactly once, and no
  other point.
* `Gaps K V E U`: the necessary conditions on the numbers, for the sets `U i` of the points which the class `i` must not cover.

The main theorem, `TheoremMain`, and the upper bound for every Steiner triple system, `TheoremUpperSteiner`, are at the end.
* `Prescribed K E F`: disjoint sets `F i` of blocks of `E`; each of them consists of at most `K` disjoint blocks, and each point
  lies on at most `K` blocks of their union.
-/

@[expose] public section

namespace Resolutions

open Finset

/-! ## Resolutions -/

section Blocks

variable {α : Type}

/-- The classes are subsets of `E`; each class covers every point of `V` exactly once; each block is in exactly one class. -/
def IsResolution (V : Finset α) (E : Finset (Finset α)) (P : Finset (Finset (Finset α))) : Prop :=
  (∀ C ∈ P, C ⊆ E ∧ ∀ v ∈ V, ∃! t, t ∈ C ∧ v ∈ t) ∧ ∀ t ∈ E, ∃! C, C ∈ P ∧ t ∈ C

/-- The number of resolutions. -/
noncomputable def numResolutions (V : Finset α) (E : Finset (Finset α)) : ℕ := Nat.card {P // IsResolution V E P}

/-- `P` is a partition of `E` into non-empty sets of disjoint blocks. -/
def IsColouring (E : Finset (Finset α)) (P : Finset (Finset (Finset α))) : Prop :=
  (∀ C ∈ P, C.Nonempty ∧ C ⊆ E ∧ ∀ t ∈ C, ∀ t' ∈ C, t ≠ t' → Disjoint t t') ∧ ∀ t ∈ E, ∃! C, C ∈ P ∧ t ∈ C

/-- The number of partitions into `q` sets of disjoint blocks. -/
noncomputable def numColourings (E : Finset (Finset α)) (q : ℕ) : ℕ := Nat.card {P // IsColouring E P ∧ P.card = q}

/-- `log R = N (N - 1) / 6 * (log (N / 2) - 3 + O(N ^ (-c)))`. -/
def Estimate (c C : ℝ) (N R : ℕ) : Prop :=
  |Real.log R - (N : ℝ) * (N - 1) / 6 * (Real.log (N / 2) - 3)| ≤ C * (N : ℝ) ^ (2 - c)

end Blocks

/-! ## The two geometries -/

section Geometries

variable {W : Type} [AddCommGroup W] [DecidableEq W]

/-- The triples of different elements of `V` with sum zero. -/
def zeroTriples (V : Finset W) : Finset (Finset W) := (V.powersetCard 3).filter fun t => ∑ x ∈ t, x = 0

/-- The points of `PG(m-1, 2)`. -/
def pgPoints (m : ℕ) : Finset (Fin m → ZMod 2) := univ.erase 0

/-- The lines of `PG(m-1, 2)`. -/
def pgLines (m : ℕ) : Finset (Finset (Fin m → ZMod 2)) := zeroTriples (pgPoints m)

/-- The lines of `AG(d, 3)`; all vectors are points. -/
def agLines (d : ℕ) : Finset (Finset (Fin d → ZMod 3)) := zeroTriples univ

end Geometries

/-- **Theorem A.** The number of resolutions of `PG(2d-1, 2)` and of `AG(d, 3)`. -/
def TheoremGeometries : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀,
    Estimate c C (2 ^ (2 * d) - 1) (numResolutions (pgPoints (2 * d)) (pgLines (2 * d))) ∧
      Estimate c C (3 ^ d) (numResolutions univ (agLines d))

/-- **Corollary C.** The lines of `PG(2d, 2)`: at least `2^(2d) + 2` sets of disjoint lines are necessary, and the number of partitions
into so many sets. -/
def TheoremEven : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀,
    (∀ P, IsColouring (pgLines (2 * d + 1)) P → 2 ^ (2 * d) + 2 ≤ P.card) ∧
      Estimate c C (2 ^ (2 * d + 1) - 1) (numColourings (pgLines (2 * d + 1)) (2 ^ (2 * d) + 2))

/-! ## Zero-sum triples with prescribed gaps -/

section ZeroSum

variable {W : Type} {ι : Type}

/-- The number of blocks which contain `v`. -/
def deg [DecidableEq W] (E : Finset (Finset W)) (v : W) : ℕ := (E.filter fun t => v ∈ t).card

/-- A zero-sum system with defect `K`. -/
structure ZeroSumSystem [AddCommGroup W] [Fintype W] [DecidableEq W] (K : ℕ) (V : Finset W) (E : Finset (Finset W)) : Prop where
  triple : ∀ t ∈ E, t ⊆ V ∧ t.card = 3 ∧ ∑ x ∈ t, x = 0
  points : Vᶜ.card ≤ K
  degree : ∀ v ∈ V, Fintype.card W ≤ 2 * deg E v + K
  two : (univ.filter fun w : W => w + w = 0).card ≤ K ∨ ∀ w : W, w + w = 0

/-- `f` gives an index to each block of `E`. The blocks of index `i` cover each point of `S i` exactly once, and no other point. -/
def IsFamily (E : Finset (Finset W)) (S : ι → Finset W) (f : E → ι) : Prop :=
  ∀ i v, (v ∈ S i → ∃! t : E, f t = i ∧ v ∈ t.1) ∧ (v ∉ S i → ∀ t : E, f t = i → v ∉ t.1)

noncomputable def numFamilies (E : Finset (Finset W)) (S : ι → Finset W) : ℕ := Nat.card {f : E → ι // IsFamily E S f}

/-- The conditions on the numbers: each class has at most `K` gaps; each point is a gap of at most `K` classes, and it lies on as many
blocks as there are other classes. -/
structure Gaps [DecidableEq W] [Fintype ι] (K : ℕ) (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W) : Prop where
  sub : ∀ i, U i ⊆ V
  size : ∀ i, (U i).card ≤ K
  name : ∀ v ∈ V, (univ.filter fun i => v ∈ U i).card + deg E v = Fintype.card ι
  name_le : ∀ v ∈ V, (univ.filter fun i => v ∈ U i).card ≤ K

/-- The conditions on the points which a class must cover: their number is divisible by `3`, and their sum is zero. -/
def Balanced [AddCommGroup W] (S : Finset W) : Prop := 3 ∣ S.card ∧ ∑ v ∈ S, v = 0

end ZeroSum

/-- **Theorem B.** For large `n = |W|` the necessary conditions are sufficient, and the number of families is
`exp (|E| (log (n / 2) - 3 + O(n ^ (-c))))`. The exponent `c` does not depend on `K`. -/
def TheoremZeroSum : Prop :=
  ∃ c > (0 : ℝ), ∀ K : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] (ι : Type) [Fintype ι]
    (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W), n₀ ≤ Fintype.card W → ZeroSumSystem K V E → Gaps K V E U →
      (∀ i, Balanced (V \ U i)) → 0 < numFamilies E (fun i => V \ U i) ∧
        |Real.log (numFamilies E fun i => V \ U i) - E.card * (Real.log (Fintype.card W / 2) - 3)| ≤
          C * (Fintype.card W : ℝ) ^ (2 - c)

/-- The two conditions `Balanced` are necessary, for every order. -/
def TheoremNecessary : Prop :=
  ∀ (W : Type) [AddCommGroup W] (ι : Type) (E : Finset (Finset W)) (S : ι → Finset W) (f : E → ι),
    (∀ t ∈ E, t.card = 3 ∧ ∑ x ∈ t, x = 0) → IsFamily E S f → ∀ i, Balanced (S i)

open Finset

section

variable {α ι : Type}

/-- The conditions on prescribed blocks. -/
structure Prescribed (K : ℕ) (E : Finset (Finset α)) (F : ι → Finset (Finset α)) : Prop where
  sub : ∀ i, F i ⊆ E
  matching : ∀ i, ∀ t ∈ F i, ∀ t' ∈ F i, t ≠ t' → Disjoint t t'
  disj : ∀ i j, i ≠ j → Disjoint (F i) (F j)
  size : ∀ i, (F i).card ≤ K
  point_le : ∀ v : α, Nat.card {t : Finset α // v ∈ t ∧ ∃ i, t ∈ F i} ≤ K

/-- The number of the distributions of the blocks over the classes `ι`, such that each class covers each point of `V` exactly once and
no other point, and the class `i` contains `F i`. -/
noncomputable def numPrescribed (V : Finset α) (E : Finset (Finset α)) (F : ι → Finset (Finset α)) : ℕ :=
  Nat.card {f : E → ι // IsFamily E (fun _ => V) f ∧ ∀ i, ∀ t : E, t.1 ∈ F i → f t = i}

end

/-- **Main theorem.** There is `c > 0` with the following properties.
1. *Zero-sum triples with prescribed gaps.* Let `E` be a zero-sum system with defect `K` on the points `V` of a finite abelian group
`W` of order `n ≥ n₀ K`, and let `U i ⊆ V` be sets with the numerical conditions `Gaps K`. The blocks of `E` can be distributed over
the classes, such that the class `i` covers each point of `V` outside `U i` exactly once and no other point, if and only if for each
`i` the number of the elements of `V \ U i` is divisible by `3` and their sum is zero. Then the number of these distributions is
`exp (|E| (log (n / 2) - 3) + O(n ^ (2 - c)))`.
2. *Resolutions.* For `d ≥ d₀` the projective space `PG(2d-1, 2)` and the affine space `AG(d, 3)` have resolutions, and with `N`
points the number of resolutions is `exp (N (N - 1) / 6 * (log (N / 2) - 3) + O(N ^ (2 - c)))`.
3. *Even dimension.* For `d ≥ d₀` the least number of sets of disjoint lines into which the lines of `PG(2d, 2)` can be partitioned is
`2 ^ (2 d) + 2`, and the number of partitions into so many sets is given by the same formula, with `N = 2 ^ (2 d + 1) - 1`.
4. *Prescribed lines.* In the situation of 2, let `F i` be sets of lines with the conditions `Prescribed K`, for `(N - 1) / 2` indices
`i`, and let `d ≥ d₀ K`. Then there are resolutions whose classes contain the sets `F i`, and their number is given by the same
formula. -/
def TheoremMain : Prop :=
  ∃ c > (0 : ℝ),
    (∀ K : ℕ, ∃ C : ℝ, ∃ n₀ : ℕ, ∀ (W : Type) [AddCommGroup W] [Fintype W] [DecidableEq W] (ι : Type) [Fintype ι]
      (V : Finset W) (E : Finset (Finset W)) (U : ι → Finset W), n₀ ≤ Fintype.card W → ZeroSumSystem K V E → Gaps K V E U →
        (0 < numFamilies E (fun i => V \ U i) ↔ ∀ i, Balanced (V \ U i)) ∧
        ((∀ i, Balanced (V \ U i)) →
          |Real.log (numFamilies E fun i => V \ U i) - E.card * (Real.log (Fintype.card W / 2) - 3)| ≤
            C * (Fintype.card W : ℝ) ^ (2 - c))) ∧
    (∃ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (0 < numResolutions (pgPoints (2 * d)) (pgLines (2 * d)) ∧
        Estimate c C (2 ^ (2 * d) - 1) (numResolutions (pgPoints (2 * d)) (pgLines (2 * d)))) ∧
      0 < numResolutions univ (agLines d) ∧ Estimate c C (3 ^ d) (numResolutions univ (agLines d))) ∧
    (∃ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (∀ P, IsColouring (pgLines (2 * d + 1)) P → 2 ^ (2 * d) + 2 ≤ P.card) ∧
        0 < numColourings (pgLines (2 * d + 1)) (2 ^ (2 * d) + 2) ∧
        Estimate c C (2 ^ (2 * d + 1) - 1) (numColourings (pgLines (2 * d + 1)) (2 ^ (2 * d) + 2))) ∧
    ∀ K : ℕ, ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (ι : Type) [Fintype ι],
      (∀ F : ι → Finset (Finset (Fin (2 * d) → ZMod 2)), 2 * Fintype.card ι + 1 = 2 ^ (2 * d) - 1 → Prescribed K (pgLines (2 * d)) F →
        0 < numPrescribed (pgPoints (2 * d)) (pgLines (2 * d)) F ∧
          Estimate c C (2 ^ (2 * d) - 1) (numPrescribed (pgPoints (2 * d)) (pgLines (2 * d)) F)) ∧
      ∀ F : ι → Finset (Finset (Fin d → ZMod 3)), 2 * Fintype.card ι + 1 = 3 ^ d → Prescribed K (agLines d) F →
        0 < numPrescribed univ (agLines d) F ∧ Estimate c C (3 ^ d) (numPrescribed univ (agLines d) F)

open Finset

/-- `E` is a Steiner triple system on the points of `α`: the blocks have three points, and two different points are contained in exactly
one block. -/
def IsSteiner {α : Type} (E : Finset (Finset α)) : Prop :=
  (∀ t ∈ E, t.card = 3) ∧ ∀ x y : α, x ≠ y → ∃! t, t ∈ E ∧ x ∈ t ∧ y ∈ t

/-- **Upper bound.** Every Steiner triple system with `N` points has at most `exp (N (N - 1) / 6 * (log (N / 2) - 3) + O(N ^ (7 / 4)))`
resolutions. -/
def TheoremUpperSteiner : Prop :=
  ∃ C : ℝ, ∃ N₀ : ℕ, ∀ (α : Type) [Fintype α] (E : Finset (Finset α)), N₀ ≤ Fintype.card α → IsSteiner E →
    (numResolutions univ E : ℝ) ≤ Real.exp ((Fintype.card α : ℝ) * (Fintype.card α - 1) / 6 * (Real.log (Fintype.card α / 2) - 3) +
      C * (Fintype.card α : ℝ) ^ (2 - 1 / 4 : ℝ))

end Resolutions
