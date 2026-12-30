module

public import Mathlib
public import Decomp.Statement
public import Decomp.Circuit

@[expose] public section

/-!
# From circuits to Hamilton cycles; transport and first consequences

* `isHamiltonCycle_cycleGraph`: the graph of a circuit on at least three points is a Hamilton cycle.
* `hasExactDecomposition_of_circuits`: disjoint circuits (and a matching) covering the edges give an exact decomposition.
* `HasExactDecomposition.iso`: transport by a graph isomorphism.
* the middle levels are the bipartite double cover of the odd graph, so that `JohnsonTheorem` contains both families.
-/

namespace Decomp

open Equiv Equiv.Perm

variable {V W : Type}

/-- The graph of a permutation: `x` is joined to `σ x`. -/
def cycleGraph (σ : Perm V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (σ x = y ∨ σ y = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section Circuit

variable [Finite V] {σ : Perm V}

lemma IsCircuit.pow_ne (h : IsCircuit σ) {n : ℕ} (hn0 : 0 < n) (hn : n < Nat.card V) (x : V) : (σ ^ n) x ≠ x := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hn
  intro hx
  have := (h.bijective_pow x).1 (a₁ := ⟨n, hn⟩) (a₂ := ⟨0, by omega⟩) (by simpa using hx)
  have := congrArg Fin.val this
  simp only at this
  omega

lemma IsCircuit.apply_ne (h : IsCircuit σ) (h2 : 2 ≤ Nat.card V) (x : V) : σ x ≠ x := by
  simpa using h.pow_ne one_pos (by omega) x

/-- The graph of a circuit on at least three points is a Hamilton cycle. -/
theorem isHamiltonCycle_cycleGraph (h : IsCircuit σ) (h3 : 3 ≤ Nat.card V) : IsHamiltonCycle (cycleGraph σ) := by
  have hne := h.apply_ne (by omega)
  have : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  refine ⟨⟨fun x y => ?_⟩, fun v => ?_⟩
  · obtain ⟨n, hn⟩ := (h x y).exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [pow_succ', Perm.mul_apply]
      exact ⟨(hne _).symm, .inl rfl⟩
  · have : (cycleGraph σ).neighborSet v = {σ v, σ.symm v} := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, cycleGraph, Set.mem_insert_iff, Set.mem_singleton_iff,
        Equiv.eq_symm_apply]
      constructor
      · rintro ⟨-, h | h⟩
        · exact .inl h.symm
        · exact .inr h
      · rintro (rfl | h)
        · exact ⟨(hne _).symm, .inl rfl⟩
        · refine ⟨?_, .inr h⟩
          rintro rfl
          exact hne _ h
    rw [this, Set.ncard_pair]
    intro he
    have : σ (σ v) = v := by rw [he, Equiv.apply_symm_apply]
    exact h.pow_ne two_pos (by omega) v (by rw [pow_two, Perm.mul_apply, this])

/-- **From circuits to an exact decomposition.** -/
theorem hasExactDecomposition_of_circuits {G : SimpleGraph V} {d : ℕ} (hG : IsRegular G d) (h3 : 3 ≤ Nat.card V)
    (σ : Fin (d / 2) → Perm V) (hσ : ∀ i, IsCircuit (σ i)) (M : SimpleGraph V) (hodd : Odd d → IsPerfectMatching M)
    (heven : Even d → M = ⊥) (hcover : ∀ x y, G.Adj x y ↔ (∃ i, σ i x = y ∨ σ i y = x) ∨ M.Adj x y)
    (hdisj : ∀ i j x y, (σ i x = y ∨ σ i y = x) → (σ j x = y ∨ σ j y = x) → i = j)
    (hM : ∀ i x y, (σ i x = y ∨ σ i y = x) → ¬ M.Adj x y) : HasExactDecomposition G d := by
  refine ⟨hG, fun i => cycleGraph (σ i), M, fun i => isHamiltonCycle_cycleGraph (hσ i) h3, hodd, heven, fun x y => ?_,
    fun i j x y h h' => hdisj i j x y h.2 h'.2, fun i x y h => hM i x y h.2⟩
  rw [hcover]
  refine or_congr_left (exists_congr fun i => (and_iff_right_of_imp ?_).symm)
  rintro h rfl
  exact (hσ i).apply_ne (by omega) x (by simpa using h)

end Circuit

/-! ## Transport -/

section Iso

lemma isRegular_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ} (h : IsRegular G d) :
    IsRegular H d := by
  intro w
  rw [← h (e.symm w), ← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext y
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
  constructor
  · intro hy
    exact ⟨e.symm y, by rw [← e.map_adj_iff]; simpa using hy, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using e.map_adj_iff.2 hx

/-- The image of a graph on `V` by a bijection. -/
def mapIso (C : SimpleGraph V) (e : V ≃ W) : C ≃g C.map e.toEmbedding := SimpleGraph.Iso.map e C

/-- Transport of an exact decomposition by an isomorphism. -/
theorem HasExactDecomposition.iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ}
    (h : HasExactDecomposition G d) : HasExactDecomposition H d := by
  obtain ⟨hG, C, M, h⟩ := h
  have hadj : ∀ (C : SimpleGraph V) (x y : W), (C.map e.toEquiv.toEmbedding).Adj x y ↔ C.Adj (e.symm x) (e.symm y) := by
    intro C x y
    rw [← (mapIso C e.toEquiv).symm.map_adj_iff]
    rfl
  refine ⟨isRegular_iso e hG, fun i => (C i).map e.toEquiv.toEmbedding, M.map e.toEquiv.toEmbedding, fun i => ?_,
    fun hd => isRegular_iso (mapIso M e.toEquiv) (h.matching_odd hd), fun hd => ?_, fun x y => ?_, fun i j x y => ?_,
    fun i x y => ?_⟩
  · exact ⟨(mapIso (C i) e.toEquiv).connected_iff.1 (h.hamilton i).connected,
      isRegular_iso (mapIso (C i) e.toEquiv) (h.hamilton i).two_neighbours⟩
  · rw [h.matching_even hd]
    ext x y
    rw [hadj]
    simp
  · rw [← e.symm.map_adj_iff, h.cover, hadj]
    simp only [hadj]
  · rw [hadj, hadj]
    exact h.cycles_disjoint i j _ _
  · rw [hadj, hadj]
    exact h.matching_disjoint i _ _

end Iso

/-! ## The middle levels as a double cover -/

/-- The middle levels are the bipartite double cover of the odd graph: complement the sets of the level `k + 1`.
(For `k = 0` the odd graph has no edge by convention.) -/
noncomputable def middleLevelsIso {k : ℕ} (hk : 0 < k) : doubleCover (oddGraph k) ≃g middleLevels k where
  toEquiv := Equiv.ofBijective
    (fun p : Subsets (2 * k + 1) k × Bool => (if p.2 then ⟨p.1.1ᶜ, .inr (by
        rw [Finset.card_compl, Fintype.card_fin, p.1.2]; omega)⟩ else ⟨p.1.1, .inl p.1.2⟩ :
      {A : Finset (Fin (2 * k + 1)) // A.card = k ∨ A.card = k + 1})) (by
    have hc : ∀ A : Finset (Fin (2 * k + 1)), Aᶜ.card = 2 * k + 1 - A.card := fun A => by
      rw [Finset.card_compl, Fintype.card_fin]
    constructor
    · rintro ⟨⟨A, hA⟩, _ | _⟩ ⟨⟨B, hB⟩, _ | _⟩ h
      · simpa using h
      · have : A = Bᶜ := by simpa using h
        have := congrArg Finset.card this
        rw [hc] at this
        omega
      · have : Aᶜ = B := by simpa using h
        have := congrArg Finset.card this
        rw [hc] at this
        omega
      · simpa using h
    · rintro ⟨A, hA | hA⟩
      · exact ⟨(⟨A, hA⟩, false), rfl⟩
      · exact ⟨(⟨Aᶜ, by rw [hc]; omega⟩, true), Subtype.ext (compl_compl A)⟩)
  map_rel_iff' := by
    have hc : ∀ A : Finset (Fin (2 * k + 1)), Aᶜ.card = 2 * k + 1 - A.card := fun A => by
      rw [Finset.card_compl, Fintype.card_fin]
    have key : ∀ A B : Finset (Fin (2 * k + 1)), A.card = k → B.card = k →
        ((A ⊂ Bᶜ ∨ Bᶜ ⊂ A) ↔ A ≠ B ∧ Disjoint A B) := by
      intro A B hA hB
      have h1 : ¬ Bᶜ ⊂ A := fun h => by
        have := Finset.card_lt_card h
        rw [hc] at this
        omega
      have h2 : A ⊂ Bᶜ ↔ Disjoint A B := by
        rw [Finset.ssubset_iff_subset_ne, Finset.subset_compl_iff_disjoint_right]
        refine and_iff_left_of_imp fun _ h => ?_
        have := congrArg Finset.card h
        rw [hc] at this
        omega
      rw [or_iff_left h1, h2]
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      rintro rfl
      rw [disjoint_self, Finset.bot_eq_empty] at h
      rw [h, Finset.card_empty] at hA
      omega
    have hlev : ∀ A B : Finset (Fin (2 * k + 1)), A.card = B.card → ¬ (A ⊂ B ∨ B ⊂ A) := by
      rintro A B h (h' | h') <;> have := Finset.card_lt_card h' <;> omega
    rintro ⟨⟨A, hA⟩, _ | _⟩ ⟨⟨B, hB⟩, _ | _⟩
    · change (A ⊂ B ∨ B ⊂ A) ↔ _ ∧ _
      exact iff_of_false (hlev A B (hA.trans hB.symm)) fun h => h.2 rfl
    · change (A ⊂ Bᶜ ∨ Bᶜ ⊂ A) ↔ (_ ∧ _) ∧ _
      rw [key A B hA hB]
      simp
    · change (Aᶜ ⊂ B ∨ B ⊂ Aᶜ) ↔ (_ ∧ _) ∧ _
      rw [or_comm, key B A hB hA, ne_comm, _root_.disjoint_comm]
      simp
    · change (Aᶜ ⊂ Bᶜ ∨ Bᶜ ⊂ Aᶜ) ↔ _ ∧ _
      exact iff_of_false (hlev _ _ (by rw [hc, hc, hA, hB])) fun h => h.2 rfl

/-- The Johnson theorem contains the theorem on the middle levels. -/
theorem middleLevelsTheorem_of_johnson (h : JohnsonTheorem) : MiddleLevelsTheorem := by
  obtain ⟨v₀, h⟩ := h
  refine ⟨v₀ + 1, fun k hk => ?_⟩
  have := (h (2 * k + 1) (by omega) k k (by omega) le_rfl (by omega) (by omega)).2
  rw [johnsonDegree_odd, ← oddGraph_eq_johnson] at this
  exact this.iso (middleLevelsIso (by omega))

end Decomp
