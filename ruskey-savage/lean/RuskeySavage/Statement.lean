module

public import RuskeySavage.Foundations

@[expose] public section

/-!
# The statement of the main theorem

* `AsymptoticRS`: there is `n0` such that for all `n ≥ n0`, every matching of `Q_n` is contained in a Hamiltonian cycle of
  `Q_n`. The integer `n0` does not depend on the matching. This is the form used in the proof: the vertices are the
  functions `Fin n → Bool`, two of them are adjacent at Hamming distance one, and a matching is a finite set of edges.
* `AsymptoticRSMathlib`: the same statement with `Subgraph.IsMatching` and `Walk.IsHamiltonianCycle` of Mathlib.
* `asymptoticRS_iff_mathlib`: the two statements are equivalent.

A version that imports only Mathlib is in `Audit/Standalone.lean`.
-/

namespace Combined

open Finset SimpleGraph RuskeySavage

/-- For all large `n`, every matching of `Q_n` is contained in a Hamiltonian cycle. -/
def AsymptoticRS : Prop :=
  ∃ n0 : ℕ, ∀ n ≥ n0, ∀ M : Finset (Sym2 (V n)), IsMatchingOf (Q n) M → ExtendsToHC (Q n) M

/-! ## The same statement with the vocabulary of Mathlib only -/

/-- The cube: two binary words are adjacent if they differ in exactly one coordinate. -/
def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := ∃! i, x i ≠ y i
  symm := ⟨fun _ _ ⟨i, hi, hu⟩ => ⟨i, Ne.symm hi, fun j hj => hu j (Ne.symm hj)⟩⟩
  loopless := ⟨fun _ ⟨_, hi, _⟩ => hi rfl⟩

/-- Asymptotic form, Mathlib vocabulary. -/
def AsymptoticRSMathlib : Prop :=
  ∃ n0 : ℕ, ∀ n ≥ n0, ∀ M : (cube n).Subgraph, M.IsMatching →
    ∃ (u : Fin n → Bool) (p : (cube n).Walk u u),
      p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges

theorem cube_eq (n : ℕ) : cube n = Q n := by
  ext x y
  change (∃! i, x i ≠ y i) ↔ hammingDist x y = 1
  rw [Fintype.existsUnique_iff_card_one]
  rfl

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `IsMatchingOf`: edges of the graph, and two distinct edges have no common end. -/
theorem isMatchingOf_iff {G : SimpleGraph α} {M : Finset (Sym2 α)} :
    IsMatchingOf G M ↔ (∀ e ∈ M, e ∈ G.edgeSet) ∧
      ∀ e ∈ M, ∀ e' ∈ M, ∀ v, v ∈ e → v ∈ e' → e = e' := by
  refine and_congr_right fun _ => ⟨fun h e he e' he' v hv hv' =>
    eq_of_deg_le_one (h v) he he' hv hv', fun h v => ?_⟩
  refine card_le_one.2 fun e he e' he' => ?_
  rw [mem_filter] at he he'
  exact h e he.1 e' he'.1 v he.2 he'.2

open Classical in
/-- The edges of a matching in the sense of Mathlib form a matching in the sense of `IsMatchingOf`. -/
theorem isMatchingOf_edgeSet {G : SimpleGraph α} {M : G.Subgraph} (hM : M.IsMatching) :
    IsMatchingOf G M.edgeSet.toFinset := by
  refine isMatchingOf_iff.2 ⟨fun e he => M.edgeSet_subset (Set.mem_toFinset.1 he), ?_⟩
  intro e he e' he' v hv hv'
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hv
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hv'
  rw [Set.mem_toFinset, Subgraph.mem_edgeSet] at he he'
  rw [hM.eq_of_adj_left he he']

/-- The finite matchings `IsMatchingOf` and the `Subgraph.IsMatching` of Mathlib give the same extension
statement. -/
theorem forall_matching_iff [Nonempty α] (G : SimpleGraph α) :
    (∀ M : Finset (Sym2 α), IsMatchingOf G M → ExtendsToHC G M) ↔
      ∀ M : G.Subgraph, M.IsMatching →
        ∃ (u : α) (p : G.Walk u u), p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  classical
  constructor
  · intro h M hM
    obtain ⟨u, p, hp, hMp⟩ := extendsToHC_iff.1 (h _ (isMatchingOf_edgeSet hM))
    exact ⟨u, p, hp, fun e he => hMp e (Set.mem_toFinset.2 he)⟩
  · intro h F hF
    let M : G.Subgraph :=
      { verts := {v | ∃ w, s(v, w) ∈ F}
        Adj := fun v w => s(v, w) ∈ F
        adj_sub := fun {v w} hvw => hF.1 _ hvw
        edge_vert := fun {v w} hvw => ⟨w, hvw⟩
        symm := ⟨fun v w hvw => by rwa [Sym2.eq_swap]⟩ }
    have hM : M.IsMatching := by
      rintro v ⟨w, hw⟩
      refine ⟨w, hw, fun w' hw' => ?_⟩
      exact Sym2.congr_right.1
        ((isMatchingOf_iff.1 hF).2 _ hw' _ hw v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
    obtain ⟨u, p, hp, hMp⟩ := h M hM
    refine extendsToHC_iff.2 ⟨u, p, hp, fun e he => hMp e ?_⟩
    induction e using Sym2.ind with
    | h a b => exact he

end Generic

/-- In a fixed dimension, the statement on `Q n` and the statement on `cube n` coincide. -/
theorem forall_matching_cube_iff (n : ℕ) :
    (∀ M : Finset (Sym2 (V n)), IsMatchingOf (Q n) M → ExtendsToHC (Q n) M) ↔
      ∀ M : (cube n).Subgraph, M.IsMatching →
        ∃ (u : Fin n → Bool) (p : (cube n).Walk u u),
          p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  rw [← forall_matching_iff (cube n), cube_eq]

theorem asymptoticRS_iff_mathlib : AsymptoticRS ↔ AsymptoticRSMathlib :=
  exists_congr fun _ => forall_congr' fun n => forall_congr' fun _ => forall_matching_cube_iff n

/-- If a set of edges extends, so do all its subsets. -/
theorem ExtendsToHC.mono {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {M N : Finset (Sym2 α)} (h : ExtendsToHC G N) (hMN : M ⊆ N) : ExtendsToHC G M := by
  obtain ⟨C, hC, hN⟩ := h
  exact ⟨C, hC, hMN.trans hN⟩

end Combined
