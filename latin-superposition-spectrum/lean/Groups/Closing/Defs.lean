module

public import Groups.Steps

/-!
# Interfaces of the sub-lots of `Closing` (§ 3 of the article)

* F1 `TypicalExists` (random choice of the split, bounded differences);
* F2 `FirstPart` (deterministic: the exceptions are assigned greedily);
* F3 `HallPart` (random bits, conflicts, Hall);
* F4 `Assembly` (`closing_of`, done).
The three statements are independent: each may be proved without the proofs of the others.
-/

@[expose] public section

namespace Groups.ClosingProof

open Finset
open scoped Classical

/-- `cl c`: `0` not reserved, `1, 2, 3, 4` = `E_A, E_B, E_C, E_*`.
`lab (i, v)`: `0` nothing, `1` = `T`, `2, 3, 4, 5` = `R^1, R^2, R^3, R^*` (for a symbol: `C^1, C^2`, `5` = `C^*`; no `1`, no `4`). -/
structure Split (M : Model) (ι : Type) where
  cl : M.Cell → Fin 5
  lab : ι × M.Nam → Fin 6

section

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

def Split.draw (S : Split M ι) : Draw M ι where
  E₀ := univ.filter fun c => S.cl c ≠ 0
  R i := univ.filter fun v => 2 ≤ S.lab (i, v)
  T i := univ.filter fun v => S.lab (i, v) = 1

/-- Both vertices of the cell `e` have the label `j` in the class `i`. -/
def Split.both (S : Split M ι) (j : Fin 6) (i : ι) (e : M.Cell) : Prop :=
  S.lab (i, (0, M.na e 0)) = j ∧ S.lab (i, (1, M.na e 1)) = j

/-- The other vertex kind. -/
def other (k : Fin 3) : Fin 3 := if k = 0 then 1 else 0

/-- The reserve of the side of a vertex: `E_A` for rows, `E_B` for columns. -/
def side (k : Fin 3) : Fin 5 := if k = 0 then 1 else 2

noncomputable def rr (a : ℝ) (n : ℕ) : ℝ := tt a n + pp a n
noncomputable def ss (a : ℝ) (n : ℕ) : ℝ := (rr a n / 4) ^ 2
noncomputable def s0 (a : ℝ) (n : ℕ) : ℕ := ⌈Real.log n ^ 2 / ss a n ^ 2⌉₊

/-- The conclusions of the lemma on the random sets (lemma 3.2). -/
structure Typical (S : Split M ι) (a : ℝ) (E : Finset M.Cell) (U : ι → Finset M.Nam) : Prop where
  cl_E : ∀ c, S.cl c ≠ 0 → c ∈ E
  lab_U : ∀ i v, S.lab (i, v) ≠ 0 → v ∉ U i
  lab_sym : ∀ i x, S.lab (i, (2, x)) ≠ 1 ∧ S.lab (i, (2, x)) ≠ 4
  sizes : S.draw.Sizes a
  b : ∀ i, ∀ v : M.Nam, v.1 ≠ 2 →
    ((univ.filter fun e : M.Cell => S.cl e ≠ 0 ∧ M.na e v.1 = v.2 ∧ S.lab (i, (other v.1, M.na e (other v.1))) = 5 ∧
      2 ≤ S.lab (i, (2, M.na e 2))).card : ℝ) ≤ pp a M.n ^ 2 * rr a M.n * M.n
  c : ∀ e ∈ E, pp a M.n * rr a M.n ^ 2 * M.n / 100 ≤
    ((univ.filter fun i => S.both 2 i e ∧ S.lab (i, (2, M.na e 2)) = 2).card : ℝ)
  d : ∀ i, ∀ v : M.Nam, v.1 ≠ 2 → v ∉ U i → pp a M.n ^ 2 * rr a M.n * M.n / 100 ≤
    ((univ.filter fun e : M.Cell => S.cl e = side v.1 ∧ M.na e v.1 = v.2 ∧
      S.lab (i, (other v.1, M.na e (other v.1))) = 3 ∧ S.lab (i, (2, M.na e 2)) = 3).card : ℝ)
  e : ∀ i z, ((2 : Fin 3), z) ∉ U i → pp a M.n * rr a M.n ^ 2 * M.n / 200 ≤
    ((univ.filter fun e : M.Cell => S.cl e = 3 ∧ M.na e 2 = z ∧ S.both 4 i e).card : ℝ)
  f_index : ∀ z, pp a M.n * M.n / 5 ≤ ((univ.filter fun i => S.lab (i, (2, z)) = 5).card : ℝ)
  f_cell : ∀ z, pp a M.n * M.n / 5 ≤ ((univ.filter fun e : M.Cell => S.cl e = 4 ∧ M.na e 2 = z).card : ℝ)
  f_good_i : ∀ i z, ((2 : Fin 3), z) ∉ U i → ss a M.n * pp a M.n * M.n / 10 ≤
    ((univ.filter fun e : M.Cell => S.cl e = 4 ∧ M.na e 2 = z ∧ S.both 5 i e).card : ℝ)
  f_good_e : ∀ e ∈ E, ss a M.n * pp a M.n * M.n / 10 ≤
    ((univ.filter fun i => S.lab (i, (2, M.na e 2)) = 5 ∧ S.both 5 i e).card : ℝ)
  g : ∀ z, ∀ J : Finset ι, ∀ Q : Finset M.Cell, (∀ i ∈ J, ((2 : Fin 3), z) ∉ U i) → (∀ e ∈ Q, e ∈ E ∧ M.na e 2 = z) →
    s0 a M.n ≤ J.card → s0 a M.n ≤ Q.card →
    ss a M.n / 2 * J.card * Q.card ≤ (((J ×ˢ Q).filter fun p => S.both 5 p.1 p.2).card : ℝ)

/-- The assignment of the exceptions. -/
structure First (S : Split M ι) (Eh : Finset M.Cell) (Vh : ι → Finset M.Nam) (F0 : ι → Finset M.Cell) : Prop where
  sub : ∀ i, F0 i ⊆ Eh
  disj : ∀ i j, i ≠ j → Disjoint (F0 i) (F0 j)
  matching : ∀ i, M.Matching (F0 i)
  cover : ∀ c ∈ Eh, S.cl c = 0 → ∃ i, c ∈ F0 i
  untouched : ∀ i, ∀ c ∈ F0 i, S.cl c ≠ 4
  inside : ∀ i v, v ∉ Vh i → M.deg (F0 i) v = 0
  exact : ∀ i, ∀ v ∈ Vh i, v ∉ S.draw.R i → M.deg (F0 i) v = 1
  vert : ∀ i, ∀ c ∈ F0 i, S.lab (i, (0, M.na c 0)) ≠ 5 ∧ S.lab (i, (1, M.na c 1)) ≠ 5
  sym : ∀ i x, S.lab (i, (2, x)) = 5 → M.deg (F0 i) (2, x) = 0

end

def TypicalExists : Prop :=
  ∀ a, Small a → ∀ K : ℕ, ∃ n₀ : ℕ, ∀ (M : Model) (ι : Type) [Fintype ι] [DecidableEq ι] (E : Finset M.Cell)
    (U : ι → Finset M.Nam), n₀ ≤ M.n → Setting M K E U → ∃ S : Split M ι, Typical S a E U

def FirstPart : Prop :=
  ∀ a, Small a → ∀ K : ℕ, ∃ n₀ : ℕ, ∀ (M : Model) (ι : Type) [Fintype ι] [DecidableEq ι] (E : Finset M.Cell)
    (U : ι → Finset M.Nam), n₀ ≤ M.n → Setting M K E U → ∀ S : Split M ι, Typical S a E U →
      ∀ Eh Vh, S.draw.Rest a E U Eh Vh → ∃ F0 : ι → Finset M.Cell, First S Eh Vh F0

def HallPart : Prop :=
  ∀ a, Small a → ∀ K : ℕ, ∃ n₀ : ℕ, ∀ (M : Model) (ι : Type) [Fintype ι] [DecidableEq ι] (E : Finset M.Cell)
    (U : ι → Finset M.Nam), n₀ ≤ M.n → Setting M K E U → ∀ S : Split M ι, Typical S a E U →
      ∀ Eh Vh, S.draw.Rest a E U Eh Vh → ∀ F0 : ι → Finset M.Cell, First S Eh Vh F0 →
        ∃ F : ι → Finset M.Cell, (∀ e, e ∈ Eh ↔ ∃ i, e ∈ F i) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
          (∀ i, M.Matching (F i)) ∧ (∀ i v, v ∉ Vh i → M.deg (F i) v = 0) ∧
          ∀ i, ∀ v ∈ Vh i, v ∉ S.draw.R i ∨ v.1 = 2 → M.deg (F i) v = 1

end Groups.ClosingProof
