module

public import Decomp.Count.Statement
public import Decomp.Cycles
public import ArcMarginals.Applications.Counting.Graphs

@[expose] public section

/-!
# Decompositions: adding and removing a cycle or a matching

* `numDec_pos_iff`: there is a decomposition in the sense of `HasExactDecomposition` if and only if `numDec` is positive.
* `IsDec.insert`, `IsDec.erase`: adding and removing one Hamilton cycle.
* `numDec_step_le`: upper bound by the number of Hamilton cycles; `le_numDec_step`: lower bound by the number of circuits, each decomposition
  being obtained from at most `m + 2` circuits.
* `numDec_matching`: a perfect matching is put aside.
-/

set_option linter.unusedSectionVars false

namespace Decomp.Count

open Finset Decomp

variable {V : Type} [Fintype V] [DecidableEq V] {H C M : SimpleGraph V} {S : Set (SimpleGraph V)} {m : ℕ}

lemma cyc_edge [Nonempty V] (h : IsHamiltonCycle C) : ∃ x y, C.Adj x y := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have : (C.neighborSet x).Nonempty := by
    rw [← Set.ncard_pos, h.two_neighbours x]; exact two_pos
  exact ⟨x, this.some, this.some_mem⟩

lemma logic_insert {h c e m : Prop} (h1 : h ∧ ¬ c ↔ e ∨ m) (h2 : c → h) : h ↔ (c ∨ e) ∨ m := by tauto

lemma logic_matching {g p e : Prop} (h1 : g ∧ ¬ p ↔ e) (h2 : p → g) : g ↔ e ∨ p := by tauto

/-- A cycle of `H` is not a part of `H \ C` if it is `C`. -/
lemma not_mem_of_sdiff [Nonempty V] (hC : IsHamiltonCycle C) (h : IsDec (H \ C) m S M) : C ∉ S := by
  intro hS
  obtain ⟨x, y, hxy⟩ := cyc_edge hC
  exact ((h.cover x y).2 (.inl ⟨C, hS, hxy⟩)).2 hxy

lemma IsDec.insert [Nonempty V] (hC : IsHamiltonCycle C) (hH : C ≤ H) (h : IsDec (H \ C) m S M) : IsDec H (m + 2) (insert C S) M := by
  have no : ∀ C' ∈ S, ∀ x y, C.Adj x y → ¬ C'.Adj x y := fun C' h' x y hx hy => ((h.cover x y).2 (.inl ⟨C', h', hy⟩)).2 hx
  refine ⟨?_, ?_, fun hd => h.matching_odd ?_, fun hd => h.matching_even ?_, fun x y => ?_, ?_, ?_⟩
  · rintro C' (rfl | h')
    exacts [hC, h.hamilton _ h']
  · rw [Set.ncard_insert_of_notMem (not_mem_of_sdiff hC h) (Set.toFinite _), h.card]; omega
  · rw [Nat.odd_iff] at hd ⊢; omega
  · rw [Nat.even_iff] at hd ⊢; omega
  · have h1 := h.cover x y
    rw [SimpleGraph.sdiff_adj] at h1
    have h2 := @hH x y
    simp only [Set.mem_insert_iff, exists_eq_or_imp]
    exact logic_insert h1 h2
  · rintro C₁ (rfl | h₁) C₂ (rfl | h₂) x y e₁ e₂
    · rfl
    · exact absurd e₂ (no _ h₂ x y e₁)
    · exact absurd e₁ (no _ h₁ x y e₂)
    · exact h.cycles_disjoint _ h₁ _ h₂ x y e₁ e₂
  · rintro C₁ (rfl | h₁) x y e₁ e₂
    · exact ((h.cover x y).2 (.inr e₂)).2 e₁
    · exact h.matching_disjoint _ h₁ x y e₁ e₂

lemma IsDec.erase (h : IsDec H (m + 2) S M) (hC : C ∈ S) : IsDec (H \ C) m (S \ {C}) M := by
  refine ⟨fun C' h' => h.hamilton _ h'.1, ?_, fun hd => h.matching_odd ?_, fun hd => h.matching_even ?_, fun x y => ?_,
    fun C₁ h₁ C₂ h₂ => h.cycles_disjoint _ h₁.1 _ h₂.1, fun C₁ h₁ => h.matching_disjoint _ h₁.1⟩
  · rw [Set.ncard_diff_singleton_of_mem hC, h.card]; omega
  · rw [Nat.odd_iff] at hd ⊢; omega
  · rw [Nat.even_iff] at hd ⊢; omega
  · rw [SimpleGraph.sdiff_adj, h.cover x y]
    constructor
    · rintro ⟨⟨C', h', e⟩ | e, no⟩
      · exact .inl ⟨C', ⟨h', fun c => no (Set.mem_singleton_iff.1 c ▸ e)⟩, e⟩
      · exact .inr e
    · rintro (⟨C', h', e⟩ | e)
      · exact ⟨.inl ⟨C', h'.1, e⟩, fun e' => h'.2 (h.cycles_disjoint _ h'.1 _ hC x y e e')⟩
      · exact ⟨.inr e, fun e' => h.matching_disjoint _ hC x y e' e⟩

/-! ## The relation with `HasExactDecomposition` -/

/-- An ordered decomposition gives an unordered one. -/
lemma isDec_range [Nonempty V] {G : SimpleGraph V} {d : ℕ} {C : Fin (d / 2) → SimpleGraph V} (h : IsExactDecomposition G d C M) :
    IsDec G d (Set.range C) M := by
  have inj : Function.Injective C := fun i j hij => by
    obtain ⟨x, y, e⟩ := cyc_edge (h.hamilton i)
    exact h.cycles_disjoint i j x y e (hij ▸ e)
  refine ⟨?_, ?_, h.matching_odd, h.matching_even, fun x y => ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact h.hamilton i
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_fin]
  · rw [h.cover]; simp
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ x y e e'
    exact congrArg C (h.cycles_disjoint i j x y e e')
  · rintro _ ⟨i, rfl⟩ x y e; exact h.matching_disjoint i x y e

/-- An unordered decomposition can be ordered. -/
lemma IsDec.exists_order {G : SimpleGraph V} {d : ℕ} (h : IsDec G d S M) : ∃ C : Fin (d / 2) → SimpleGraph V, IsExactDecomposition G d C M := by
  have : Fintype S := Fintype.ofFinite _
  have e : S ≃ Fin (d / 2) := Fintype.equivFinOfCardEq (by rw [← h.card, Set.ncard_eq_toFinset_card', Set.toFinset_card])
  refine ⟨fun i => (e.symm i).1, fun i => h.hamilton _ (e.symm i).2, h.matching_odd, h.matching_even, fun x y => ?_, fun i j x y a b => ?_,
    fun i => h.matching_disjoint _ (e.symm i).2⟩
  · rw [h.cover]
    refine or_congr_left ⟨fun ⟨C, hC, a⟩ => ⟨e ⟨C, hC⟩, by simpa using a⟩, fun ⟨i, a⟩ => ⟨_, (e.symm i).2, a⟩⟩
  · exact e.symm.injective (Subtype.ext (h.cycles_disjoint _ (e.symm i).2 _ (e.symm j).2 x y a b))

/-- `numDec` is positive exactly when there is an exact decomposition. -/
theorem numDec_pos_iff [Nonempty V] {G : SimpleGraph V} {d : ℕ} (hG : IsRegular G d) : 0 < numDec G d ↔ HasExactDecomposition G d := by
  unfold numDec
  rw [Set.ncard_pos (Set.toFinite _)]
  constructor
  · rintro ⟨⟨S, M⟩, h⟩
    obtain ⟨C, hC⟩ := IsDec.exists_order (show IsDec G d S M from h)
    exact ⟨hG, C, M, hC⟩
  · rintro ⟨-, C, M, h⟩
    exact ⟨(Set.range C, M), isDec_range h⟩

/-! ## One cycle -/

/-- The Hamilton cycles of a graph. -/
def cycSet (H : SimpleGraph V) : Set (SimpleGraph V) := {C | C ≤ H ∧ IsHamiltonCycle C}

open Classical in
/-- **Upper bound, one step.** -/
lemma numDec_step_le {K : ℕ} (hK : ∀ C ∈ cycSet H, numDec (H \ C) m ≤ K) : numDec H (m + 2) ≤ (cycSet H).ncard * K := by
  have hsub : decSet H (m + 2) ⊆ ⋃ C ∈ (cycSet H).toFinset, (fun p : Set (SimpleGraph V) × SimpleGraph V => (insert C p.1, p.2)) '' decSet (H \ C) m := by
    rintro ⟨S, M⟩ h
    replace h : IsDec H (m + 2) S M := h
    have : S.Nonempty := by
      rw [← Set.ncard_pos, h.card]; omega
    obtain ⟨C, hC⟩ := this
    refine Set.mem_iUnion₂.2 ⟨C, Set.mem_toFinset.2 ⟨fun x y e => (h.cover x y).2 (.inl ⟨C, hC, e⟩), h.hamilton _ hC⟩, (S \ {C}, M), h.erase hC, ?_⟩
    simp only [Set.insert_diff_singleton, Set.insert_eq_of_mem hC]
  unfold numDec at *
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Finset.set_ncard_biUnion_le _ _).trans ?_)
  rw [Set.ncard_eq_toFinset_card', ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun C hC => (Set.ncard_image_le (Set.toFinite _)).trans (hK C (Set.mem_toFinset.1 hC))

/-- At most two circuits have the same graph. -/
lemma circuit_two {σ τ : Equiv.Perm V} (hσ : Decomp.IsCircuit σ) (hτ : Decomp.IsCircuit τ) (h3 : 3 ≤ Fintype.card V) (e : cycleGraph τ = cycleGraph σ) :
    τ = σ ∨ τ = σ⁻¹ := by
  have ne : ∀ ρ : Equiv.Perm V, Decomp.IsCircuit ρ → ∀ x, ρ x ≠ x := fun ρ h x => h.apply_ne (by rw [Nat.card_eq_fintype_card]; omega) x
  have key : ∀ ρ ρ' : Equiv.Perm V, Decomp.IsCircuit ρ → cycleGraph ρ = cycleGraph ρ' →
      Applications.Counting.edgesOf ρ ⊆ Applications.Counting.edgesOf ρ' := by
    intro ρ ρ' h e s hs
    obtain ⟨x, -, rfl⟩ := mem_image.1 hs
    have h1 : (cycleGraph ρ').Adj x (ρ x) := e ▸ ⟨(ne ρ h x).symm, .inl rfl⟩
    rcases h1.2 with h2 | h2
    · exact mem_image.2 ⟨x, mem_univ _, by rw [h2]⟩
    · exact mem_image.2 ⟨ρ x, mem_univ _, by rw [h2]; exact Sym2.eq_swap⟩
  exact Applications.Counting.eq_or_eq_inv_of_edgesOf hσ hτ h3 (Subset.antisymm (key _ _ hτ e) (key _ _ hσ e.symm))

open Classical in
/-- **Lower bound, one step.** A decomposition arises from at most `m + 2` circuits: the choice of one of its cycles and of an orientation. -/
lemma le_numDec_step (h3 : 3 ≤ Fintype.card V) {K : ℕ} (T : Finset (Equiv.Perm V)) (hT : ∀ σ ∈ T, Decomp.IsCircuit σ ∧ ∀ x, H.Adj x (σ x))
    (hK : ∀ σ ∈ T, K ≤ numDec (H \ cycleGraph σ) m) : T.card * K ≤ (m + 2) * numDec H (m + 2) := by
  have ne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have ham : ∀ σ ∈ T, IsHamiltonCycle (cycleGraph σ) := fun σ h => isHamiltonCycle_cycleGraph (hT σ h).1 (by rwa [Nat.card_eq_fintype_card])
  have le : ∀ σ ∈ T, cycleGraph σ ≤ H := by
    rintro σ h x y ⟨-, rfl | rfl⟩
    exacts [(hT σ h).2 x, ((hT σ h).2 y).symm]
  let X : Finset (Σ _ : Equiv.Perm V, Set (SimpleGraph V) × SimpleGraph V) := T.sigma fun σ => (decSet (H \ cycleGraph σ) m).toFinset
  have hX : T.card * K ≤ X.card := by
    rw [card_sigma, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun σ h => ?_
    rw [← Set.ncard_eq_toFinset_card']; exact hK σ h
  let φ : (Σ _ : Equiv.Perm V, Set (SimpleGraph V) × SimpleGraph V) → Set (SimpleGraph V) × SimpleGraph V :=
    fun z => (insert (cycleGraph z.1) z.2.1, z.2.2)
  have mX : ∀ z ∈ X, z.1 ∈ T ∧ IsDec (H \ cycleGraph z.1) m z.2.1 z.2.2 := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_sigma.1 hz
    exact ⟨h1, Set.mem_toFinset.1 h2⟩
  have maps : ∀ z ∈ X, φ z ∈ (decSet H (m + 2)).toFinset := fun z hz => by
    obtain ⟨h1, h2⟩ := mX z hz
    exact Set.mem_toFinset.2 (h2.insert (ham _ h1) (le _ h1))
  have fib : ∀ p ∈ (decSet H (m + 2)).toFinset, (X.filter fun z => φ z = p).card ≤ m + 2 := by
    rintro ⟨S, M⟩ hp
    have hp' : IsDec H (m + 2) S M := Set.mem_toFinset.1 hp
    -- the circuit determines the element of the fibre
    have h1 : (X.filter fun z => φ z = (S, M)).card ≤ (T.filter fun σ => cycleGraph σ ∈ S).card := by
      refine card_le_card_of_injOn (fun z => z.1) (fun z hz => ?_) fun z hz z' hz' e => ?_
      · obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hz)
        exact mem_coe.2 (mem_filter.2 ⟨(mX z a).1, by have c := congrArg Prod.fst b; change insert (cycleGraph z.1) z.2.1 = S at c; rw [← c]; exact Set.mem_insert _ _⟩)
      · obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hz)
        obtain ⟨a', b'⟩ := mem_filter.1 (mem_coe.1 hz')
        obtain ⟨σ, S₁, M₁⟩ := z
        obtain ⟨σ', S₂, M₂⟩ := z'
        obtain rfl : σ = σ' := e
        have c1 : insert (cycleGraph σ) S₁ = insert (cycleGraph σ) S₂ := (congrArg Prod.fst b).trans (congrArg Prod.fst b').symm
        have c2 : M₁ = M₂ := (congrArg Prod.snd b).trans (congrArg Prod.snd b').symm
        have n1 : cycleGraph σ ∉ S₁ := not_mem_of_sdiff (ham _ (mX _ a).1) (mX _ a).2
        have n2 : cycleGraph σ ∉ S₂ := not_mem_of_sdiff (ham _ (mX _ a').1) (mX _ a').2
        have c3 : S₁ = S₂ := by
          rw [← Set.insert_diff_self_of_notMem n1, ← Set.insert_diff_self_of_notMem n2, c1]
        rw [c2, c3]
    -- two orientations for each cycle
    have h2 : (T.filter fun σ => cycleGraph σ ∈ S).card ≤ 2 * ((T.filter fun σ => cycleGraph σ ∈ S).image cycleGraph).card := by
      refine card_le_mul_card_image _ 2 fun C hC => ?_
      obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hC
      refine (card_le_card (t := {σ, σ⁻¹}) fun τ hτ => ?_).trans card_le_two
      obtain ⟨a, b⟩ := mem_filter.1 hτ
      rw [mem_insert, mem_singleton]
      exact circuit_two (hT _ (mem_filter.1 hσ).1).1 (hT _ (mem_filter.1 a).1).1 h3 b
    have h3 : ((T.filter fun σ => cycleGraph σ ∈ S).image cycleGraph).card ≤ (m + 2) / 2 := by
      rw [← hp'.card, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun C hC => ?_) (Set.toFinite _)
      obtain ⟨σ, hσ, rfl⟩ := mem_image.1 (mem_coe.1 hC)
      exact (mem_filter.1 hσ).2
    omega
  have h := card_le_mul_card_image_of_maps_to maps (m + 2) fib
  rw [← Set.ncard_eq_toFinset_card'] at h
  exact hX.trans h

/-! ## The matching -/

/-- A perfect matching is put aside. -/
lemma numDec_matching {G P : SimpleGraph V} (hm : Even m) (hP : IsPerfectMatching P) (hG : P ≤ G) : numDec (G \ P) m ≤ numDec G (m + 1) := by
  refine Set.ncard_le_ncard_of_injOn (fun p => (p.1, P)) (fun p hp => ?_) (fun p hp p' hp' e => ?_) (Set.toFinite _)
  · obtain ⟨S, M⟩ := p
    have h : IsDec (G \ P) m S M := hp
    have hM := h.matching_even hm
    subst hM
    have cov := fun x y => h.cover x y
    simp only [SimpleGraph.sdiff_adj, SimpleGraph.bot_adj, or_false] at cov
    refine ⟨h.hamilton, by rw [h.card]; rw [Nat.even_iff] at hm; omega, fun _ => hP, fun h' => absurd h' (Nat.not_even_iff_odd.2 hm.add_one),
      fun x y => ?_, h.cycles_disjoint, fun C hC x y e e' => ((cov x y).2 ⟨C, hC, e⟩).2 e'⟩
    have h1 := cov x y
    have h2 := @hG x y
    exact logic_matching h1 h2
  · have h : IsDec (G \ P) m p.1 p.2 := hp
    have h' : IsDec (G \ P) m p'.1 p'.2 := hp'
    exact Prod.ext (Prod.mk.inj e).1 ((h.matching_even hm).trans (h'.matching_even hm).symm)

/-- Without cycle there is at most one decomposition. -/
lemma numDec_le_one {G : SimpleGraph V} {d : ℕ} (hd : d / 2 = 0) : numDec G d ≤ 1 := by
  refine (Set.ncard_le_one_iff (Set.toFinite _)).2 ?_
  rintro ⟨S, M⟩ ⟨S', M'⟩ h h'
  have h1 : IsDec G d S M := h
  have h2 : IsDec G d S' M' := h'
  have e1 : S = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (h1.card.trans hd)
  have e2 : S' = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (h2.card.trans hd)
  subst e1 e2
  have : M = M' := by
    ext x y
    have a := h1.cover x y
    have b := h2.cover x y
    simp only [Set.mem_empty_iff_false, false_and, exists_false, false_or] at a b
    rw [← a, ← b]
  rw [this]

end Decomp.Count
