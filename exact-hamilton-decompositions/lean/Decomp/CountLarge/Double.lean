module

public import Decomp.CountLarge.Class
public import Decomp.Count.Basic

@[expose] public section

/-!
# Two double countings

* `sum_numDec_rest`: a decomposition of `K ⊔ L` arises from at most `m ^ |κ|` sequences of circuits indexed by `κ`.
* `sum_classes`: the partitions of `L` in groups, the good outcomes in the groups and the factorizations of the rests inject in the pairs made of a sequence of
  disjoint circuits of `L` and of a factorization of its rest. So the number of ways to share the rest between the groups is not lost.
-/

set_option linter.unusedSectionVars false

namespace Decomp.CountLarge

open Finset Decomp Decomp.Count Decomp.Thin Decomp.Extract Decomp.Large

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Decompositions and sequences of circuits -/

section Dec

variable {κ : Type} [Fintype κ] {K L : SimpleGraph V} {m : ℕ} {S : Set (SimpleGraph V)} {M : SimpleGraph V} {T : κ → Equiv.Perm V}

/-- At most two circuits for each cycle. -/
lemma card_circuits (h3 : 3 ≤ Fintype.card V) (S : Set (SimpleGraph V)) : Nat.card {σ : Equiv.Perm V // Decomp.IsCircuit σ ∧ cycleGraph σ ∈ S} ≤ 2 * S.ncard := by
  classical
  let X : Finset (Equiv.Perm V) := univ.filter fun σ => Decomp.IsCircuit σ ∧ cycleGraph σ ∈ S
  have e : Nat.card {σ : Equiv.Perm V // Decomp.IsCircuit σ ∧ cycleGraph σ ∈ S} = #X := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_of_subtype _ fun σ => by simp [X]
  have h2 : #X ≤ 2 * #(X.image cycleGraph) := by
    refine card_le_mul_card_image _ 2 fun C hC => ?_
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hC
    refine (card_le_card (t := {σ, σ⁻¹}) fun τ hτ => ?_).trans card_le_two
    obtain ⟨a, b⟩ := mem_filter.1 hτ
    rw [mem_insert, mem_singleton]
    exact circuit_two (mem_filter.1 hσ).2.1 (mem_filter.1 a).2.1 h3 b
  have h4 : #(X.image cycleGraph) ≤ S.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun C hC => ?_) (Set.toFinite _)
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 (mem_coe.1 hC)
    exact (mem_filter.1 hσ).2.2
  rw [e]; omega

/-- The cycles of a decomposition of the rest are not among the removed ones. -/
lemma not_removed [Nonempty V] (h3 : 3 ≤ Nat.card V) (hK : ∀ x y, L.Adj x y → ¬ K.Adj x y) (hT : IsPeel L T) (h : IsDec (K ⊔ rest L T) m S M) (a : κ) :
    cycleGraph (T a) ∉ S := by
  intro c
  obtain ⟨x, y, hxy⟩ := cyc_edge (isHamiltonCycle_cycleGraph (hT.circuit a) h3)
  rcases (h.cover x y).2 (.inl ⟨_, c, hxy⟩) with h1 | h1
  · exact hK x y (hT.le a hxy) h1
  · exact h1.2 ⟨a, hxy⟩

lemma removed_disj [Nonempty V] (h3 : 3 ≤ Nat.card V) (hK : ∀ x y, L.Adj x y → ¬ K.Adj x y) (hT : IsPeel L T) (h : IsDec (K ⊔ rest L T) m S M) :
    Disjoint S (Set.range fun a => cycleGraph (T a)) := by
  refine Set.disjoint_left.2 fun C hC hC' => ?_
  obtain ⟨a, rfl⟩ := hC'
  exact not_removed h3 hK hT h a hC

/-- Adding the removed circuits. -/
lemma isDec_add [Nonempty V] (h3 : 3 ≤ Nat.card V) (hK : ∀ x y, L.Adj x y → ¬ K.Adj x y) (hT : IsPeel L T) (h : IsDec (K ⊔ rest L T) m S M) :
    IsDec (K ⊔ L) (m + 2 * Fintype.card κ) (S ∪ Set.range fun a => cycleGraph (T a)) M := by
  have ham := fun a => isHamiltonCycle_cycleGraph (hT.circuit a) h3
  have no : ∀ a x y, (cycleGraph (T a)).Adj x y → ¬ (K ⊔ rest L T).Adj x y := by
    rintro a x y h1 (h2 | h2)
    · exact hK x y (hT.le a h1) h2
    · exact h2.2 ⟨a, h1⟩
  have inj : Function.Injective fun a => cycleGraph (T a) := by
    intro a b e
    obtain ⟨x, y, hxy⟩ := cyc_edge (ham a)
    exact hT.disj a b x y hxy (by have e' : cycleGraph (T a) = cycleGraph (T b) := e; rw [← e']; exact hxy)
  refine ⟨?_, ?_, fun ho => h.matching_odd ?_, fun he => h.matching_even ?_, fun x y => ?_, ?_, ?_⟩
  · rintro C (hC | ⟨a, rfl⟩)
    exacts [h.hamilton C hC, ham a]
  · rw [Set.ncard_union_eq (removed_disj h3 hK hT h) (Set.toFinite _) (Set.toFinite _), h.card,
      ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  · rw [Nat.odd_iff] at ho ⊢; omega
  · rw [Nat.even_iff] at he ⊢; omega
  · constructor
    · intro hxy
      by_cases c : ∃ a, (cycleGraph (T a)).Adj x y
      · obtain ⟨a, ha⟩ := c
        exact .inl ⟨_, .inr ⟨a, rfl⟩, ha⟩
      · rcases (h.cover x y).1 (hxy.elim .inl fun h => .inr ⟨h, c⟩) with ⟨C, hC, e⟩ | e
        · exact .inl ⟨C, .inl hC, e⟩
        · exact .inr e
    · have big : (K ⊔ rest L T).Adj x y → (K ⊔ L).Adj x y := fun hh => hh.elim .inl fun h => .inr h.1
      rintro (⟨C, hC | ⟨a, rfl⟩, e⟩ | e)
      · exact big ((h.cover x y).2 (.inl ⟨C, hC, e⟩))
      · exact .inr (hT.le a e)
      · exact big ((h.cover x y).2 (.inr e))
  · rintro C (hC | ⟨a, rfl⟩) C' (hC' | ⟨b, rfl⟩) x y e e'
    · exact h.cycles_disjoint C hC C' hC' x y e e'
    · exact absurd ((h.cover x y).2 (.inl ⟨C, hC, e⟩)) (no b x y e')
    · exact absurd ((h.cover x y).2 (.inl ⟨C', hC', e'⟩)) (no a x y e)
    · rw [hT.disj a b x y e e']
  · rintro C (hC | ⟨a, rfl⟩) x y e e'
    · exact h.matching_disjoint C hC x y e e'
    · exact no a x y e ((h.cover x y).2 (.inr e'))

/-- **The number of sequences for each decomposition.** -/
theorem sum_numDec_rest (h3 : 3 ≤ Nat.card V) (hK : ∀ x y, L.Adj x y → ¬ K.Adj x y) (𝒯 : Finset (κ → Equiv.Perm V)) (hT : ∀ T ∈ 𝒯, IsPeel L T) :
    ∑ T ∈ 𝒯, numDec (K ⊔ rest L T) m ≤ (m + 2 * Fintype.card κ) ^ Fintype.card κ * numDec (K ⊔ L) (m + 2 * Fintype.card κ) := by
  classical
  have ne : Nonempty V := (Nat.card_pos_iff.1 (by omega)).1
  set m' := m + 2 * Fintype.card κ with hm'
  let B : decSet (K ⊔ L) m' → Type := fun p => κ → {σ : Equiv.Perm V // Decomp.IsCircuit σ ∧ cycleGraph σ ∈ p.1.1}
  let φ : (Σ T : 𝒯, decSet (K ⊔ rest L T.1) m) → Σ p : decSet (K ⊔ L) m', B p := fun z =>
    ⟨⟨(z.2.1.1 ∪ Set.range fun a => cycleGraph (z.1.1 a), z.2.1.2), isDec_add h3 hK (hT _ z.1.2) z.2.2⟩,
      fun a => ⟨z.1.1 a, (hT _ z.1.2).circuit a, .inr ⟨a, rfl⟩⟩⟩
  have hφ : Function.Injective φ := by
    rintro ⟨⟨T, h1⟩, ⟨⟨S, M⟩, h2⟩⟩ ⟨⟨T', h1'⟩, ⟨⟨S', M'⟩, h2'⟩⟩ e
    have e1 : (S ∪ Set.range fun a => cycleGraph (T a)) = S' ∪ Set.range fun a => cycleGraph (T' a) := congrArg (fun z : Σ p : decSet (K ⊔ L) m', B p => z.1.1.1) e
    have e2 : M = M' := congrArg (fun z : Σ p : decSet (K ⊔ L) m', B p => z.1.1.2) e
    have e3 : T = T' := funext fun a => congrArg (fun z : Σ p : decSet (K ⊔ L) m', B p => (z.2 a).1) e
    subst e2 e3
    have n1 : Disjoint S (Set.range fun a => cycleGraph (T a)) := removed_disj h3 hK (hT _ h1) h2
    have n2 : Disjoint S' (Set.range fun a => cycleGraph (T a)) := removed_disj h3 hK (hT _ h1) h2'
    have e4 : S = S' := by
      rw [← Set.union_diff_cancel_right (Set.disjoint_iff.1 n1), ← Set.union_diff_cancel_right (Set.disjoint_iff.1 n2), e1]
    subst e4
    rfl
  have h := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_sigma, Nat.card_sigma] at h
  have l : ∑ T : 𝒯, Nat.card (decSet (K ⊔ rest L T.1) m) = ∑ T ∈ 𝒯, numDec (K ⊔ rest L T) m := sum_coe_sort 𝒯 fun T => numDec (K ⊔ rest L T) m
  rw [l] at h
  refine h.trans ?_
  have r : ∀ p : decSet (K ⊔ L) m', Nat.card (B p) ≤ m' ^ Fintype.card κ := fun p => by
    have hp : IsDec (K ⊔ L) m' p.1.1 p.1.2 := p.2
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := κ)]
    refine Nat.pow_le_pow_left ((card_circuits (by rwa [← Nat.card_eq_fintype_card]) _).trans ?_) _
    rw [hp.card]; omega
  refine (sum_le_card_nsmul _ _ _ fun p _ => r p).trans (le_of_eq ?_)
  rw [smul_eq_mul, card_univ, ← Nat.card_eq_fintype_card, mul_comm]; rfl

end Dec

/-! ## The classes -/

section Classes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G L : SimpleGraph V} {d h D : ℕ} {e e' : ℝ} {t : ι → ℕ} {S : ι → SimpleGraph V}

lemma un_adj {F : ι → SimpleGraph V} {x y : V} : (un F univ).Adj x y ↔ ∃ i, (F i).Adj x y := ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, mem_univ _, h⟩⟩

/-- The sequences of all the groups, as one sequence. -/
abbrev flat {n : ι → ℕ} (ω : ∀ i, Fin (n i) → Equiv.Perm V) : (Σ i, Fin (n i)) → Equiv.Perm V := fun z => ω z.1 z.2

lemma Groups.adj (H : Groups G d L h D e t S) (x y : V) : L.Adj x y ↔ ∃ i, (S i).Adj x y := by rw [← H.union, un_adj]

lemma flat_peel (H : Groups G d L h D e t S) {ω : Outc V t} (hω : ∀ i, IsPeel (S i) (ω i)) : IsPeel L (flat ω) := by
  refine ⟨fun z => (hω z.1).circuit z.2, fun z x y hh => (H.adj x y).2 ⟨z.1, (hω z.1).le z.2 hh⟩, ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ x y h1 h2
  obtain rfl := H.disj i j x y ((hω i).le a h1) ((hω j).le b h2)
  rw [(hω i).disj a b x y h1 h2]

lemma flat_rest (H : Groups G d L h D e t S) {ω : Outc V t} (hω : ∀ i, IsPeel (S i) (ω i)) : un (fun i => rest (S i) (ω i)) univ = rest L (flat ω) := by
  ext x y
  rw [un_adj]
  constructor
  · rintro ⟨i, h1, h2⟩
    refine ⟨(H.adj x y).2 ⟨i, h1⟩, ?_⟩
    rintro ⟨⟨j, b⟩, hb⟩
    obtain rfl := H.disj i j x y h1 ((hω j).le b hb)
    exact h2 ⟨b, hb⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi⟩ := (H.adj x y).1 h1
    exact ⟨i, hi, fun ⟨a, ha⟩ => h2 ⟨⟨i, a⟩, ha⟩⟩

lemma flat_fac (H : Groups G d L h D e t S) {ω : Outc V t} (hω : ∀ i, IsPeel (S i) (ω i)) {n : ι → ℕ} {Ψ : ∀ i, Fin (n i) → Equiv.Perm V}
    (hΨ : ∀ i, IsFac (rest (S i) (ω i)) (Ψ i)) : IsFac (rest L (flat ω)) (flat Ψ) := by
  refine ⟨fun z => (hΨ z.1).two z.2, ?_, fun x y => ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ x y h1 h2
    obtain rfl := H.disj i j x y ((hΨ i).le a h1).1 ((hΨ j).le b h2).1
    rw [(hΨ i).disj a b x y h1 h2]
  · rw [← flat_rest H hω, un_adj]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨a, ha⟩ := ((hΨ i).cover x y).1 hi
      exact ⟨⟨i, a⟩, ha⟩
    · rintro ⟨⟨i, a⟩, ha⟩
      exact ⟨i, ((hΨ i).cover x y).2 ⟨a, ha⟩⟩

/-- **The classes are forgotten without loss.** -/
theorem sum_classes (A : {S : ι → SimpleGraph V // Groups G d L h D e t S} → Finset (Outc V t)) (hA : ∀ S, ∀ ω ∈ A S, GoodOut G d e' t S.1 ω)
    (𝒯 : Finset ((Σ i, Fin (t i - hf t i)) → Equiv.Perm V)) (h𝒯 : ∀ T, IsPeel L T → IsNear G d (rest L T) (2 * ∑ i, hf t i) e' → T ∈ 𝒯) :
    ∑ᶠ S, ∑ ω ∈ A S, ∏ i, nFac (Fin (hf t i)) (rest (S.1 i) (ω i)) ≤ ∑ T ∈ 𝒯, nFac (Σ i, Fin (hf t i)) (rest L T) := by
  classical
  have fF : Fintype {S : ι → SimpleGraph V // Groups G d L h D e t S} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  let X := Σ S : {S : ι → SimpleGraph V // Groups G d L h D e t S}, Σ ω : A S, ∀ i, {Ψ : Fin (hf t i) → Equiv.Perm V // IsFac (rest (S.1 i) (ω.1 i)) Ψ}
  let Y := Σ T : 𝒯, {Ψ : (Σ i, Fin (hf t i)) → Equiv.Perm V // IsFac (rest L T.1) Ψ}
  let φ : X → Y := fun z => ⟨⟨flat z.2.1.1, h𝒯 _ (flat_peel z.1.2 (hA _ _ z.2.1.2).1) (by rw [← flat_rest z.1.2 (hA _ _ z.2.1.2).1]; exact (hA _ _ z.2.1.2).2)⟩,
    ⟨flat fun i => (z.2.2 i).1, flat_fac z.1.2 (hA _ _ z.2.1.2).1 fun i => (z.2.2 i).2⟩⟩
  have hφ : Function.Injective φ := by
    rintro ⟨⟨S, hS⟩, ⟨ω, hω⟩, Ψ⟩ ⟨⟨S', hS'⟩, ⟨ω', hω'⟩, Ψ'⟩ eq
    have e1 : flat ω = flat ω' := congrArg (fun z : Y => z.1.1) eq
    have e2 : (flat fun i => (Ψ i).1) = flat fun i => (Ψ' i).1 := congrArg (fun z : Y => z.2.1) eq
    have e3 : ω = ω' := funext fun i => funext fun a => congrFun e1 ⟨i, a⟩
    have e4 : ∀ i, (Ψ i).1 = (Ψ' i).1 := fun i => funext fun a => congrFun e2 ⟨i, a⟩
    subst e3
    have recov : ∀ (S : ι → SimpleGraph V) (hS : Groups G d L h D e t S) (hω : ω ∈ A ⟨S, hS⟩) (Ψ : ∀ i, {Ψ : Fin (hf t i) → Equiv.Perm V // IsFac (rest (S i) (ω i)) Ψ}) i x y,
        (S i).Adj x y ↔ (∃ a, (cycleGraph (ω i a)).Adj x y) ∨ ∃ a, (cycleGraph ((Ψ i).1 a)).Adj x y := by
      intro S hS hω Ψ i x y
      have h1 := ((Ψ i).2.cover x y)
      have h2 := (hA ⟨S, hS⟩ ω hω).1 i
      constructor
      · intro h3
        by_cases c : ∃ a, (cycleGraph (ω i a)).Adj x y
        · exact .inl c
        · exact .inr (h1.1 ⟨h3, c⟩)
      · rintro (⟨a, ha⟩ | h3)
        · exact h2.le a ha
        · exact (h1.2 h3).1
    have e5 : S = S' := funext fun i => by
      ext x y
      rw [recov S hS hω Ψ i x y, recov S' hS' hω' Ψ' i x y, e4]
    subst e5
    have e6 : Ψ = Ψ' := funext fun i => Subtype.ext (e4 i)
    rw [e6]
  have h1 := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_sigma, Nat.card_sigma] at h1
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq (sum_coe_sort 𝒯 fun T => nFac (Σ i, Fin (hf t i)) (rest L T))))
  refine sum_congr rfl fun S _ => ?_
  rw [Nat.card_sigma, ← sum_coe_sort (A S)]
  exact sum_congr rfl fun ω _ => by rw [Nat.card_pi]; rfl

end Classes

end

end Decomp.CountLarge
