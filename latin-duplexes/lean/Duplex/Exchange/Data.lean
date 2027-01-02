module

public import Duplex.Patch.Data
public import Duplex.Dense.Basic

@[expose] public section

/-!
# What the exchange of cells requires from the selection and from the grid

`Table` is the incidence of a Latin square: letters of three types, one of each type in a cell, and one cell for two letters
of distinct types. `Selection` contains the layers of removed cells and letters, the domains and the centres.
`Grid` contains the signatures, the charges and the boxes. Both are output structures of earlier parts of the proof.
-/

namespace Duplex.Exchange
open Finset Scales Patch
open scoped Classical

/-- The general statements on boxes use the classical instances. -/
noncomputable scoped instance (priority := 10000) classicalFin (m : ℕ) : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)

/-- Cells with one letter of each of three types. Two letters of distinct types are on one cell, `join v w`. -/
structure Table (V Cell : Type) [Fintype V] [Fintype Cell] (n : ℕ) where
  A : Cell → Finset V
  ty : V → Fin 3
  lab : Cell → Fin 3 → V
  join : V → V → Cell
  ty_lab : ∀ e t, ty (lab e t) = t
  mem_A : ∀ {v e}, v ∈ A e ↔ lab e (ty v) = v
  join_left : ∀ v w, ty v ≠ ty w → v ∈ A (join v w)
  join_right : ∀ v w, ty v ≠ ty w → w ∈ A (join v w)
  linear : ∀ e e' v w, v ≠ w → v ∈ A e → w ∈ A e → v ∈ A e' → w ∈ A e' → e = e'
  card_star : ∀ v, #{e | v ∈ A e} = n
  card_letters : Fintype.card V = 3 * n

variable {V Cell : Type} [Fintype V] [Fintype Cell] {n : ℕ}

/-- **Input from the selection.** The layers are `0, …, m`. In the layer `i` the cells `R i` were removed one by one, and the
letters `X i` with all their cells; `dom i` is the domain at the end of this layer, and `F` is the last set of centres. -/
structure Selection (B : Table V Cell n) (E : Exps) where
  m : ℕ
  F : Finset Cell
  R : ℕ → Finset Cell
  X : ℕ → Finset V
  dom : ℕ → Finset Cell
  m_le : m ≤ E.top
  card_F : n ^ᵣ (2 - E.u / 2) ≤ #F
  /-- The domains decrease. -/
  anti : ∀ i j, i ≤ j → j ≤ m → dom j ⊆ dom i
  /-- The last domain has no removed cell. -/
  off : ∀ i ≤ m, ∀ e ∈ dom m, e ∉ R i ∧ Disjoint (B.A e) (X i)
  /-- A cell which touches a last centre can only disappear by one of the two kinds of removal. -/
  seen : ∀ i ≤ m, ∀ f ∈ F, ∀ e, ¬ Disjoint (B.A e) (B.A f) → (∀ j ≤ i, e ∉ R j ∧ Disjoint (B.A e) (X j)) → e ∈ dom i
  card_R : ∀ i ≤ m, (#(R i) : ℝ) ≤ n ^ᵣ (1 + E.s i + E.ε)
  card_X₀ : (#(X 0) : ℝ) ≤ n ^ᵣ (E.s₀ + E.Δ + E.ε)
  card_X : ∀ i ≤ m, 0 < i → (#(X i) : ℝ) ≤ n ^ᵣ (E.s i + E.b + E.ε)
  deg_R₀ : ∀ v ∉ X 0, (#{e ∈ R 0 | v ∈ B.A e} : ℝ) ≤ n ^ᵣ (1 - E.Δ)
  deg_R : ∀ v, (∀ i ≤ m, v ∉ X i) → (#{e | (∃ i ≤ m, e ∈ R i) ∧ v ∈ B.A e} : ℝ) ≤ n ^ᵣ (1 - E.b)

/-- All the letters whose stars were removed. -/
noncomputable def Selection.Xs {B : Table V Cell n} {E : Exps} (S : Selection B E) : Finset V := (range (S.m + 1)).biUnion S.X

/-- **Input from the count of signatures.** `box i` is the grid of the layer `i`. -/
structure Grid {B : Table V Cell n} {E : Exps} (S : Selection B E) (G : Type) [AddCommGroup G] where
  a : V → G
  c : V → ℝ
  gauge : Gauge G
  M : ℕ → ℕ
  box : (i : ℕ) → G → Fin (M i)
  c_nonneg : ∀ v, 0 ≤ c v
  c_X : ∀ v ∈ S.Xs, c v = 0
  c_sum : ∑ v, c v ≤ n ^ᵣ (2 * E.u)
  /-- A box has the size of the allowed error. -/
  near : ∀ i ≤ S.m, ∀ g g', box i g = box i g' → g - g' ∈ gauge.ball (err E n i)
  /-- A translate of a box meets at most four boxes. -/
  shift : ∀ i ≤ S.m, ∀ β g, #{β' | ∃ x, box i x = β ∧ box i (x + g) = β'} ≤ 4
  /-- At the initial layer: the number of boxes, and of boxes near a value. -/
  card_zero : (M 0 : ℝ) ≤ n * n ^ᵣ (2 * E.s₀)
  close_zero : ∀ g, #{β | ∃ g', box 0 g' = β ∧ g' - g ∈ gauge.ball (err E n 0)} ≤ 16
  /-- Few boxes of the layer `i + 1` contain the signature of a cell which was present at the end of the layer `i`:
  for the cells without removed letter, for those with one given removed letter, and for the differences at a letter. -/
  few_cells : ∀ i < S.m, (#{β | ∃ e ∈ S.dom i, Disjoint (B.A e) S.Xs ∧ box (i + 1) (∑ v ∈ B.A e, a v) = β} : ℝ) ≤
    n ^ᵣ (1 - 3 * E.s i + 300 * E.b)
  few_role : ∀ i < S.m, ∀ v ∈ S.Xs, (#{β | ∃ e ∈ S.dom i, B.A e ∩ S.Xs = {v} ∧
    box (i + 1) (∑ w ∈ B.A e, a w) = β} : ℝ) ≤ n ^ᵣ (1 - 3 * E.s i + 300 * E.b)
  few_diff : ∀ i < S.m, (#{β | ∃ e ∈ S.dom i, ∃ e' ∈ S.dom i, ∃ v ∈ B.A e ∩ B.A e', B.A e ∩ S.Xs ⊆ {v} ∧
    B.A e' ∩ S.Xs ⊆ {v} ∧ box (i + 1) (∑ w ∈ B.A e, a w - ∑ w ∈ B.A e', a w) = β} : ℝ) ≤
    n ^ᵣ (1 - 3 * E.s i + 300 * E.b)

noncomputable section

/-- The incidence of a Latin square. -/
def ofLatin {L : Square n} (hL : IsLatin L) : Table (Dense.Letter n) (Dense.Cell n) n where
  A := ProperPlex.latin L
  ty v := v.1
  lab e t := (t, ProperPlex.label L t e)
  join v w := if h : ∃ e, v ∈ ProperPlex.latin L e ∧ w ∈ ProperPlex.latin L e then h.choose else (v.2, v.2)
  ty_lab _ _ := rfl
  mem_A := by
    intro v e
    rw [Dense.mem_label]
    exact ⟨fun h => Prod.ext rfl h, fun h => congrArg Prod.snd h⟩
  join_left v w h := by
    obtain ⟨e, he⟩ := ((Dense.proper hL).labels _ _ h).2 (v.2, w.2)
    have h' : ∃ e, v ∈ ProperPlex.latin L e ∧ w ∈ ProperPlex.latin L e :=
      ⟨e, Dense.mem_label.mpr (congrArg Prod.fst he), Dense.mem_label.mpr (congrArg Prod.snd he)⟩
    rw [dif_pos h']
    exact h'.choose_spec.1
  join_right v w h := by
    obtain ⟨e, he⟩ := ((Dense.proper hL).labels _ _ h).2 (v.2, w.2)
    have h' : ∃ e, v ∈ ProperPlex.latin L e ∧ w ∈ ProperPlex.latin L e :=
      ⟨e, Dense.mem_label.mpr (congrArg Prod.fst he), Dense.mem_label.mpr (congrArg Prod.snd he)⟩
    rw [dif_pos h']
    exact h'.choose_spec.2
  linear _ _ _ _ h h1 h2 h3 h4 := Dense.linear hL h h1 h2 h3 h4
  card_star v := by convert Dense.card_star hL v
  card_letters := by simp

end

end Duplex.Exchange
