module

public import GrayFine.Gluing.Order

/-!
# The pairs of adjacent ordinary layers

The pairs are numbered by `Fin m`, and `I a` is the set of the pairs that contain the layer `a`.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V)
open scoped Classical

noncomputable section

namespace GrayFine.Glue

variable {b : ℕ} (φ : (Fin (2 ^ b - 4) ⊕ V 2) ≃ V b)

/-- Two ordinary layers are adjacent. -/
def adjO (a a' : Fin (2 ^ b - 4)) : Prop := (Q b).Adj (φ (.inl a)) (φ (.inl a'))

/-- The pairs of adjacent ordinary layers. -/
def Pr : Finset (Fin (2 ^ b - 4) × Fin (2 ^ b - 4)) := univ.filter fun p => p.1 < p.2 ∧ adjO φ p.1 p.2

/-- The number of the pairs. -/
def mm : ℕ := (Pr φ).card

/-- The numbering of the pairs. -/
def idx : Fin (mm φ) ≃ Pr φ := (Pr φ).equivFin.symm

/-- The pairs that contain the layer `a`. -/
def II (a : Fin (2 ^ b - 4)) : Finset (Fin (mm φ)) := univ.filter fun i => (idx φ i).1.1 = a ∨ (idx φ i).1.2 = a

lemma idx_spec (i : Fin (mm φ)) : (idx φ i).1.1 < (idx φ i).1.2 ∧ adjO φ (idx φ i).1.1 (idx φ i).1.2 :=
  (mem_filter.mp (idx φ i).2).2

lemma II_card (a : Fin (2 ^ b - 4)) : (II φ a).card = (univ.filter fun a' => adjO φ a a').card := by
  refine card_bij (fun i _ => if (idx φ i).1.1 = a then (idx φ i).1.2 else (idx φ i).1.1) (fun i hi => ?_) (fun i hi j hj h => ?_) fun a' ha' => ?_
  · have h1 := idx_spec φ i
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    split
    · next h => exact h ▸ h1.2
    · next h =>
      have h2 : (idx φ i).1.2 = a := (mem_filter.mp hi).2.resolve_left h
      exact h2 ▸ h1.2.symm
  · have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have h1 := (idx_spec φ i).1
    have h2 := (idx_spec φ j).1
    refine (idx φ).injective (Subtype.ext (Prod.ext ?_ ?_))
    · by_cases e1 : (idx φ i).1.1 = a <;> by_cases e2 : (idx φ j).1.1 = a
      · rw [e1, e2]
      · have e3 := hj'.resolve_left e2
        rw [ite_eq_left e1, ite_eq_right e2] at h
        rw [e1, h] at h1; rw [e3] at h2
        exact absurd h1 (lt_asymm h2)
      · have e3 := hi'.resolve_left e1
        rw [ite_eq_right e1, ite_eq_left e2] at h
        rw [e2, ← h] at h2; rw [e3] at h1
        exact absurd h1 (lt_asymm h2)
      · rw [ite_eq_right e1, ite_eq_right e2] at h
        exact h
    · by_cases e1 : (idx φ i).1.1 = a <;> by_cases e2 : (idx φ j).1.1 = a
      · rw [ite_eq_left e1, ite_eq_left e2] at h
        exact h
      · have e3 := hj'.resolve_left e2
        rw [ite_eq_left e1, ite_eq_right e2] at h
        rw [e1, h] at h1; rw [e3] at h2
        exact absurd h1 (lt_asymm h2)
      · have e3 := hi'.resolve_left e1
        rw [ite_eq_right e1, ite_eq_left e2] at h
        rw [e2, ← h] at h2; rw [e3] at h1
        exact absurd h1 (lt_asymm h2)
      · rw [hi'.resolve_left e1, hj'.resolve_left e2]
  · have h1 : adjO φ a a' := (mem_filter.mp ha').2
    have hne : a ≠ a' := by
      rintro rfl
      exact SimpleGraph.Adj.ne h1 rfl
    rcases lt_or_gt_of_ne hne with h2 | h2
    · refine ⟨(idx φ).symm ⟨(a, a'), mem_filter.mpr ⟨mem_univ _, h2, h1⟩⟩, ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, Or.inl (by rw [Equiv.apply_symm_apply])⟩
      · rw [Equiv.apply_symm_apply]
        simp
    · refine ⟨(idx φ).symm ⟨(a', a), mem_filter.mpr ⟨mem_univ _, h2, SimpleGraph.Adj.symm h1⟩⟩, ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, Or.inr (by rw [Equiv.apply_symm_apply])⟩
      · rw [Equiv.apply_symm_apply]
        simp [hne.symm]

lemma II_sum : ∑ a, (II φ a).card = 2 * mm φ := by
  simp only [II, card_filter]
  rw [sum_comm]
  have h (i : Fin (mm φ)) : ∑ a, (if (idx φ i).1.1 = a ∨ (idx φ i).1.2 = a then 1 else 0) = 2 := by
    rw [← card_filter]
    have h1 : (univ.filter fun a => (idx φ i).1.1 = a ∨ (idx φ i).1.2 = a) = {(idx φ i).1.1, (idx φ i).1.2} := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor <;> rintro (h | h) <;> simp [h]
    rw [h1, card_pair (idx_spec φ i).1.ne]
  simp_rw [h]
  simp [mul_comm]

/-- The degree of a layer. -/
lemma layer_deg (a : Fin (2 ^ b - 4)) :
    (II φ a).card + (univ.filter fun s : V 2 => (Q b).Adj (φ (.inl a)) (φ (.inr s))).card = b := by
  have h1 : (univ.filter fun x : V b => (Gray3.Q b).Adj (φ (.inl a)) x).card = b := Gray3.Q_degree b _
  rw [II_card, card_filter, card_filter]
  rw [card_filter, ← Equiv.sum_comp φ, Fintype.sum_sum_type] at h1
  convert h1
  exact Iff.rfl

/-- The counts of Section 2: equation (4.1). -/
theorem pairs_count (hb : 2 ≤ b) : 2 * mm φ ≤ 2 ^ b * b ∧ 2 ^ b * b ≤ 2 * mm φ + 8 * b ∧ (∀ a, (II φ a).card ≤ b) := by
  have h4 : 4 ≤ 2 ^ b := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have h1 : ∀ a, (II φ a).card ≤ b := fun a => by have := layer_deg φ a; omega
  have h2 : ∑ a, (II φ a).card + ∑ a, (univ.filter fun s : V 2 => (Q b).Adj (φ (.inl a)) (φ (.inr s))).card = (2 ^ b - 4) * b := by
    rw [← sum_add_distrib, sum_congr rfl fun a _ => layer_deg φ a]
    simp
  have h3 : ∑ a, (univ.filter fun s : V 2 => (Q b).Adj (φ (.inl a)) (φ (.inr s))).card ≤ 4 * b := by
    simp only [card_filter]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ b fun s _ => ?_).trans (le_of_eq (by simp))
    rw [← card_filter]
    have h5 : (univ.filter fun x : V b => (Gray3.Q b).Adj x (φ (.inr s))).card = b := Gray3.Q_degree' b _
    refine le_trans (card_le_card_of_injOn (fun a => φ (.inl a)) (fun a ha => ?_) fun a _ a' _ h => ?_) h5.le
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
    · exact Sum.inl.inj (φ.injective h)
  rw [II_sum] at h2
  have h6 : (2 ^ b - 4) * b + 4 * b = 2 ^ b * b := by rw [← Nat.add_mul, Nat.sub_add_cancel h4]
  exact ⟨by omega, by omega, h1⟩

/-! ### The contacts -/

variable {d : ℕ}

/-- The positions of the contacts between two layers. -/
def toCont (c : Fin (mm φ) → Finset (V d)) (hc : ∀ i j, i ≠ j → Disjoint (c i) (c j)) : Cont d (2 ^ b - 4) where
  C a a' := (univ.filter fun i => (idx φ i).1 = (a, a') ∨ (idx φ i).1 = (a', a)).biUnion c
  symm a a' := by
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact or_comm
  diag a := by
    rw [filter_eq_empty_iff.mpr, biUnion_empty]
    rintro i - (h | h) <;> have h1 := (idx_spec φ i).1 <;> rw [h] at h1 <;> exact lt_irrefl _ h1
  uniq v a a' x x' h h' := by
    obtain ⟨i, hi, hv⟩ := mem_biUnion.mp h
    obtain ⟨j, hj, hv'⟩ := mem_biUnion.mp h'
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hc i j hne) hv hv'
    subst hij
    rcases (mem_filter.mp hi).2 with h1 | h1 <;> rcases (mem_filter.mp hj).2 with h2 | h2 <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h1.symm.trans h2)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

variable {φ} {c : Fin (mm φ) → Finset (V d)} {hc : ∀ i j, i ≠ j → Disjoint (c i) (c j)}

lemma mem_toCont {a a' : Fin (2 ^ b - 4)} {v : V d} :
    v ∈ (toCont φ c hc).C a a' ↔ ∃ i, ((idx φ i).1 = (a, a') ∨ (idx φ i).1 = (a', a)) ∧ v ∈ c i := by
  simp [toCont]

lemma toCont_holes (a : Fin (2 ^ b - 4)) : (toCont φ c hc).holes a = holesOf (II φ a) c := by
  ext v
  rw [Cont.mem_holes]
  constructor
  · rintro ⟨a', h⟩
    obtain ⟨i, hi, hv⟩ := mem_toCont.mp h
    refine mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, hv⟩
    rcases hi with hi | hi
    · exact Or.inl (by rw [hi])
    · exact Or.inr (by rw [hi])
  · intro h
    obtain ⟨i, hi, hv⟩ := mem_biUnion.mp h
    rcases (mem_filter.mp hi).2 with h1 | h1
    · exact ⟨(idx φ i).1.2, mem_toCont.mpr ⟨i, Or.inl (Prod.ext h1 rfl), hv⟩⟩
    · exact ⟨(idx φ i).1.1, mem_toCont.mpr ⟨i, Or.inr (Prod.ext rfl h1), hv⟩⟩

lemma toCont_all : (toCont φ c hc).all = allB c := by
  ext v
  constructor
  · intro h
    obtain ⟨a, _, h⟩ := mem_biUnion.mp h
    rw [toCont_holes] at h
    obtain ⟨i, _, hv⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i, mem_univ _, hv⟩
  · intro h
    obtain ⟨i, _, hv⟩ := mem_biUnion.mp h
    exact (toCont φ c hc).mem_all (mem_toCont.mpr ⟨i, Or.inl rfl, hv⟩ : v ∈ (toCont φ c hc).C (idx φ i).1.1 (idx φ i).1.2)

lemma toCont_adj {a a' : Fin (2 ^ b - 4)} {v : V d} (h : v ∈ (toCont φ c hc).C a a') : adjO φ a a' := by
  obtain ⟨i, hi | hi, _⟩ := mem_toCont.mp h
  · have := (idx_spec φ i).2
    rw [hi] at this
    exact this
  · have := (idx_spec φ i).2
    rw [hi] at this
    exact SimpleGraph.Adj.symm this

lemma toCont_get (i : Fin (mm φ)) : (toCont φ c hc).C (idx φ i).1.1 (idx φ i).1.2 = c i := by
  ext v
  rw [mem_toCont]
  constructor
  · rintro ⟨j, hj | hj, hv⟩
    · have : j = i := (idx φ).injective (Subtype.ext hj)
      exact this ▸ hv
    · have h1 := (idx_spec φ j).1
      rw [hj] at h1
      exact absurd h1 (lt_asymm (idx_spec φ i).1)
  · exact fun hv => ⟨i, Or.inl rfl, hv⟩

end GrayFine.Glue
