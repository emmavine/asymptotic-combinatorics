module

public import Mathlib

@[expose] public section

/-!
# Regular bipartite relations are unions of perfect matchings (König), and splicing a matching in a permutation
-/

namespace Decomp

open Equiv Finset

section Konig

variable {A B : Type*} [Finite A] [Finite B]

/-- A regular bipartite relation of positive degree contains a perfect matching. -/
theorem exists_matching (R : A → B → Prop) {r : ℕ} (hr : 0 < r) (h1 : ∀ a, {b | R a b}.ncard = r)
    (h2 : ∀ b, {a | R a b}.ncard = r) : ∃ f : A ≃ B, ∀ a, R a (f a) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have h1' : ∀ a, #(univ.bipartiteAbove R a) = r := by
    intro a
    rw [← h1 a, Set.ncard_eq_toFinset_card']
    congr 1
    ext b
    simp [bipartiteAbove]
  have h2' : ∀ b, #(univ.bipartiteBelow R b) = r := by
    intro b
    rw [← h2 b, Set.ncard_eq_toFinset_card']
    congr 1
    ext a
    simp [bipartiteBelow]
  have hall : ∀ s : Finset A, #s ≤ #(s.biUnion fun a => univ.bipartiteAbove R a) := by
    intro s
    refine Nat.le_of_mul_le_mul_right (c := r) ?_ hr
    refine card_mul_le_card_mul R (fun a ha => ?_) fun b _ => ?_
    · rw [← h1' a]
      refine card_le_card fun b hb => ?_
      have hb' : R a b := by simpa [bipartiteAbove] using hb
      simp only [bipartiteAbove, mem_filter, mem_biUnion, mem_univ, true_and]
      exact ⟨⟨a, ha, hb'⟩, hb'⟩
    · rw [← h2' b]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
  obtain ⟨f, hf, hfR⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  have hcard : Fintype.card A = Fintype.card B := by
    refine Nat.eq_of_mul_eq_mul_right hr ?_
    refine card_mul_eq_card_mul R (fun a _ => h1' a) fun b _ => h2' b
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩), fun a => ?_⟩
  have := hfR a
  simpa [bipartiteAbove] using this

/-- **König.** A regular bipartite relation of degree `r` is a union of `r` disjoint perfect matchings. -/
theorem konig_fin (r : ℕ) (R : A → B → Prop) (h1 : ∀ a, {b | R a b}.ncard = r) (h2 : ∀ b, {a | R a b}.ncard = r) :
    ∃ M : Fin r → A ≃ B, (∀ d a, R a (M d a)) ∧ ∀ a, Function.Injective fun d => M d a := by
  induction r generalizing R with
  | zero => exact ⟨Fin.elim0, fun d => d.elim0, fun _ d => d.elim0⟩
  | succ r ih =>
    obtain ⟨f, hf⟩ := exists_matching R (Nat.succ_pos r) h1 h2
    have h1' : ∀ a, {b | R a b ∧ b ≠ f a}.ncard = r := by
      intro a
      have : {b | R a b ∧ b ≠ f a} = {b | R a b} \ {f a} := rfl
      rw [this, Set.ncard_diff_singleton_of_mem (hf a), h1, Nat.add_sub_cancel]
    have h2' : ∀ b, {a | R a b ∧ b ≠ f a}.ncard = r := by
      intro b
      have : {a | R a b ∧ b ≠ f a} = {a | R a b} \ {f.symm b} := by
        ext a
        simp [Equiv.eq_symm_apply, eq_comm]
      rw [this, Set.ncard_diff_singleton_of_mem (by simpa using hf (f.symm b)), h2, Nat.add_sub_cancel]
    obtain ⟨M, hM, hinj⟩ := ih (fun a b => R a b ∧ b ≠ f a) h1' h2'
    refine ⟨Fin.cons f M, fun d a => ?_, fun a => ?_⟩
    · refine Fin.cases (hf a) (fun d => ?_) d
      exact (hM d a).1
    · intro d d'
      refine Fin.cases ?_ (fun d => ?_) d <;> refine Fin.cases ?_ (fun d' => ?_) d'
      · exact fun _ => rfl
      · exact fun h => absurd h.symm (hM d' a).2
      · exact fun h => absurd h (hM d a).2
      · exact fun h => congrArg Fin.succ (hinj a h)

/-- König, with an arbitrary set of colours. -/
theorem konig {D : Type*} [Finite D] (R : A → B → Prop) (h1 : ∀ a, {b | R a b}.ncard = Nat.card D)
    (h2 : ∀ b, {a | R a b}.ncard = Nat.card D) :
    ∃ M : D → A ≃ B, (∀ d a, R a (M d a)) ∧ ∀ a, Function.Injective fun d => M d a := by
  obtain ⟨M, hM, hinj⟩ := konig_fin _ R h1 h2
  exact ⟨fun d => M (Finite.equivFin D d), fun d a => hM _ a, fun a => (hinj a).comp (Finite.equivFin D).injective⟩

omit [Finite A] [Finite B] in
lemma ncard_range_injective {Q : Type*} [Finite Q] {f : Q → A} (hf : Function.Injective f) :
    (Set.range f).ncard = Nat.card Q := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]

omit [Finite A] [Finite B] in
lemma symm_injective_of {Q : Type*} (P : Q → A ≃ B) (hP : ∀ a, Function.Injective fun q => P q a) (b : B) :
    Function.Injective fun q => (P q).symm b := by
  intro q q' h
  apply hP ((P q).symm b)
  simp only at h ⊢
  rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]

/-- **Changing some of the matchings.** `P` is a family of disjoint perfect matchings; the members `q` with `p q` are
replaced by prescribed disjoint matchings `M q` contained in the union of `P`. Then the other members can be changed so
that the new family is again disjoint, with the same union. -/
theorem exists_exchange {Q : Type*} [Finite Q] (P : Q → A ≃ B) (hP : ∀ a, Function.Injective fun q => P q a)
    (p : Q → Prop) (M : {q // p q} → A ≃ B) (hM : ∀ a, Function.Injective fun q => M q a)
    (hMP : ∀ q a, ∃ q', P q' a = M q a) :
    ∃ N : Q → A ≃ B, (∀ q hq, N q = M ⟨q, hq⟩) ∧ (∀ a, Function.Injective fun q => N q a) ∧
      ∀ a b, (∃ q, N q a = b) ↔ ∃ q, P q a = b := by
  classical
  have hcard : Nat.card Q = Nat.card {q // p q} + Nat.card {q // ¬ p q} := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl p)]
  have hrow : ∀ a, {b | (∃ q, P q a = b) ∧ ¬ ∃ q, M q a = b}.ncard = Nat.card {q // ¬ p q} := by
    intro a
    have : {b | (∃ q, P q a = b) ∧ ¬ ∃ q, M q a = b} = Set.range (fun q => P q a) \ Set.range fun q => M q a := rfl
    rw [this, Set.ncard_diff (by rintro _ ⟨q, rfl⟩; exact hMP q a), ncard_range_injective (hP a), ncard_range_injective (hM a), hcard,
      Nat.add_sub_cancel_left]
  have hcol : ∀ b, {a | (∃ q, P q a = b) ∧ ¬ ∃ q, M q a = b}.ncard = Nat.card {q // ¬ p q} := by
    intro b
    have : {a | (∃ q, P q a = b) ∧ ¬ ∃ q, M q a = b} =
        Set.range (fun q => (P q).symm b) \ Set.range fun q => (M q).symm b := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_range, Equiv.symm_apply_eq, @eq_comm _ b]
    rw [this, Set.ncard_diff, ncard_range_injective (symm_injective_of P hP b), ncard_range_injective (symm_injective_of M hM b), hcard, Nat.add_sub_cancel_left]
    rintro _ ⟨q, rfl⟩
    obtain ⟨q', h⟩ := hMP q ((M q).symm b)
    exact ⟨q', by simp only; rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]⟩
  obtain ⟨N, hN, hNinj⟩ := konig (D := {q // ¬ p q}) (fun a b => (∃ q, P q a = b) ∧ ¬ ∃ q, M q a = b) hrow hcol
  let N' : Q → A ≃ B := fun q => if h : p q then M ⟨q, h⟩ else N ⟨q, h⟩
  have h1 : ∀ q (hq : p q), N' q = M ⟨q, hq⟩ := fun q hq => dif_pos hq
  have h2 : ∀ q (hq : ¬ p q), N' q = N ⟨q, hq⟩ := fun q hq => dif_neg hq
  have hinj : ∀ a, Function.Injective fun q => N' q a := by
    intro a q q' h
    simp only at h
    by_cases hq : p q <;> by_cases hq' : p q'
    · rw [h1 q hq, h1 q' hq'] at h
      exact congrArg Subtype.val (hM a h)
    · rw [h1 q hq, h2 q' hq'] at h
      exact absurd ⟨_, h⟩ (hN ⟨q', hq'⟩ a).2
    · rw [h2 q hq, h1 q' hq'] at h
      exact absurd ⟨_, h.symm⟩ (hN ⟨q, hq⟩ a).2
    · rw [h2 q hq, h2 q' hq'] at h
      exact congrArg Subtype.val (hNinj a h)
  refine ⟨N', h1, hinj, fun a b => ?_⟩
  have hsub : Set.range (fun q => N' q a) ⊆ Set.range fun q => P q a := by
    rintro _ ⟨q, rfl⟩
    by_cases hq : p q
    · simp only [h1 q hq]
      exact hMP _ a
    · simp only [h2 q hq]
      exact (hN ⟨q, hq⟩ a).1
  have := Set.eq_of_subset_of_ncard_le hsub (by rw [ncard_range_injective (hP a), ncard_range_injective (hinj a)]) (Set.toFinite _)
  exact Set.ext_iff.1 this b

end Konig

section Splice

variable {V : Type*}

open Classical in
/-- The permutation equal to `M` on the points of `p` and to `σ` elsewhere; `σ` and `M` both send `p` to `q`. -/
noncomputable def splice (σ : Perm V) {p q : V → Prop} (h : ∀ x, p x ↔ q (σ x)) (M : {x // p x} ≃ {y // q y}) : Perm V :=
  (Perm.ofSubtype (p := p) (M.trans (σ.subtypeEquiv h).symm)).trans σ

variable (σ : Perm V) {p q : V → Prop} (h : ∀ x, p x ↔ q (σ x)) (M : {x // p x} ≃ {y // q y})

lemma splice_of_mem {x : V} (hx : p x) : splice σ h M x = M ⟨x, hx⟩ := by
  classical
  rw [splice, Equiv.trans_apply, Perm.ofSubtype_apply_of_mem _ hx, Equiv.trans_apply]
  have := (σ.subtypeEquiv h).apply_symm_apply (M ⟨x, hx⟩)
  exact congrArg Subtype.val this

lemma splice_of_notMem {x : V} (hx : ¬ p x) : splice σ h M x = σ x := by
  classical
  rw [splice, Equiv.trans_apply, Perm.ofSubtype_apply_of_not_mem _ hx]

end Splice

end Decomp
