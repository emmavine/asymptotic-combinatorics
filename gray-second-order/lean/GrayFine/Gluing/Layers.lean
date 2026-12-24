module

public import GrayFine.Gluing.Ham

/-!
# Section 10.1: the ordinary layers

The ordinary layers are numbered by `Fin n`. The contacts between the layers `a` and `b` are at the positions `C a b`.
`X a` is the set of horizontal edges chosen in layer `a`, and `ρ a` is the matching that arrives in layer `a`; the edges of `ρ (a + 1)` are the edges
of `X a` that are opened. The graph `gr i` consists of the layers with number less than `i`.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V)
open scoped Classical

noncomputable section

namespace GrayFine.Glue

/-- The positions of the contacts between the ordinary layers. -/
structure Cont (d n : ℕ) where
  C : Fin n → Fin n → Finset (V d)
  symm : ∀ a b, C a b = C b a
  diag : ∀ a, C a a = ∅
  uniq : ∀ v a b a' b', v ∈ C a b → v ∈ C a' b' → (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')

namespace Cont

variable {d n : ℕ} (K : Cont d n)

/-- The holes of a layer. -/
def holes (a : Fin n) : Finset (V d) := univ.biUnion (K.C a)

/-- All positions of contacts. -/
def all : Finset (V d) := univ.biUnion K.holes

lemma mem_holes {a : Fin n} {v : V d} : v ∈ K.holes a ↔ ∃ b, v ∈ K.C a b := by simp [holes]

lemma mem_all {a b : Fin n} {v : V d} (h : v ∈ K.C a b) : v ∈ K.all :=
  mem_biUnion.mpr ⟨a, mem_univ _, K.mem_holes.mpr ⟨b, h⟩⟩

lemma partner {v : V d} {a b b' : Fin n} (h : v ∈ K.C a b) (h' : v ∈ K.C a b') : b = b' := by
  rcases K.uniq v a b a b' h h' with ⟨_, h1⟩ | ⟨h1, h2⟩
  · exact h1
  · exact h2.trans h1

lemma ne {v : V d} {a b : Fin n} (h : v ∈ K.C a b) : a ≠ b := by
  rintro rfl
  rw [K.diag] at h
  exact notMem_empty _ h

variable (X ρ : ℕ → SimpleGraph (V d))

/-- The vertical edges at `v` between the layers `a` and `b`. -/
def vert (v : V d) (a b : Fin n) : Prop :=
  v ∈ K.C a b ∨ (b.val = a.val + 1 ∧ v ∈ ends (ρ b.val)) ∨ (a.val = b.val + 1 ∧ v ∈ ends (ρ a.val))

lemma vert_symm {v : V d} {a b : Fin n} (h : K.vert ρ v a b) : K.vert ρ v b a := by
  rcases h with h | h | h
  · exact Or.inl (K.symm a b ▸ h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

lemma vert_ne {v : V d} {a b : Fin n} (h : K.vert ρ v a b) : a ≠ b := by
  rcases h with h | h | h
  · exact K.ne h
  · rintro rfl; omega
  · rintro rfl; omega

/-- The graph of the layers with number less than `i`. -/
def gr (i : ℕ) : SimpleGraph (V d × Fin n) where
  Adj p q := p.2.val < i ∧ q.2.val < i ∧
    ((p.2 = q.2 ∧ (X p.2.val).Adj p.1 q.1 ∧ ¬ (ρ (p.2.val + 1)).Adj p.1 q.1) ∨ (p.1 = q.1 ∧ K.vert ρ p.1 p.2 q.2))
  symm := ⟨fun p q ⟨h1, h2, h3⟩ => ⟨h2, h1, by
    rcases h3 with ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h3.symm, h3 ▸ h4.symm, h3 ▸ fun h => h5 h.symm⟩
    · exact Or.inr ⟨h3.symm, h3 ▸ K.vert_symm ρ h4⟩⟩⟩
  loopless := ⟨fun p ⟨_, _, h⟩ => by
    rcases h with ⟨_, h, _⟩ | ⟨_, h⟩
    · exact h.ne rfl
    · exact K.vert_ne ρ h rfl⟩

/-- The vertices with a pending edge. -/
def pend (i : ℕ) (p : V d × Fin n) : Prop :=
  p.2.val < i ∧ ((∃ b : Fin n, i ≤ b.val ∧ p.1 ∈ K.C p.2 b) ∨ (p.2.val + 1 = i ∧ p.1 ∈ ends (ρ i)))

/-- The local conditions on the first `i` layers. -/
structure Loc (i : ℕ) : Prop where
  zero : ρ 0 = ⊥
  layer : ∀ a : Fin n, a.val < i → LayerGraph K.all (K.holes a) (ρ a.val) (X a.val)
  le : ∀ a : Fin n, a.val < i → ρ (a.val + 1) ≤ X a.val
  matching : ∀ a : Fin n, a.val < i → ∀ v, deg (ρ (a.val + 1)) v ≤ 1
  disj : ∀ a ≤ i, Disjoint (ends (ρ a)) K.all

variable {K X ρ}

lemma mem_ends' {R : SimpleGraph (V d)} {v : V d} : v ∈ ends R ↔ ∃ w, R.Adj v w := by simp [ends]

lemma ends_bot : ends (⊥ : SimpleGraph (V d)) = ∅ := by
  ext v
  simp [ends]

lemma deg_ends {R : SimpleGraph (V d)} (hR : ∀ v, deg R v ≤ 1) (v : V d) : deg R v = if v ∈ ends R then 1 else 0 := by
  split
  · next h =>
    obtain ⟨w, hw⟩ := mem_ends'.mp h
    have h1 : 0 < deg R v := (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw⟩
    have := hR v
    omega
  · next h =>
    rw [deg, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    exact fun w hw => h (mem_ends'.mpr ⟨w, hw⟩)

/-- **Every vertex has degree two, if the pending edges are counted.** -/
theorem deg_gr {i : ℕ} (hi : i ≤ n) (hL : K.Loc X ρ i) (p : V d × Fin n) (hp : p.2.val < i) :
    deg (K.gr X ρ i) p + (if K.pend ρ i p then 1 else 0) = 2 := by
  obtain ⟨v, a⟩ := p
  simp only at hp
  set S := {w | (X a.val).Adj v w ∧ ¬ (ρ (a.val + 1)).Adj v w}
  set U := {b : Fin n | b.val < i ∧ K.vert ρ v a b}
  have hN : (K.gr X ρ i).neighborSet (v, a) = (fun w => (w, a)) '' S ∪ (fun b => (v, b)) '' U := by
    ext ⟨w, b⟩
    constructor
    · rintro ⟨_, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
      · exact Or.inl ⟨w, h4, Prod.ext rfl h3⟩
      · exact Or.inr ⟨b, ⟨h2, h4⟩, Prod.ext h3 rfl⟩
    · rintro (⟨w', h1, h2⟩ | ⟨b', ⟨h0, h1⟩, h2⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact ⟨hp, hp, Or.inl ⟨rfl, h1⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact ⟨hp, h0, Or.inr ⟨rfl, h1⟩⟩
  have hdis : Disjoint ((fun w => (w, a)) '' S) ((fun b => (v, b)) '' U) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, _, rfl⟩ ⟨b, ⟨_, h1⟩, h2⟩
    exact K.vert_ne ρ h1 (congrArg Prod.snd h2).symm
  have hdeg : deg (K.gr X ρ i) (v, a) = S.ncard + U.ncard := by
    rw [deg, hN, Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  have hlay := hL.layer a hp
  -- the horizontal edges
  have hS : S.ncard + (if v ∈ ends (ρ (a.val + 1)) then 1 else 0) = if v ∈ K.holes a ∪ ends (ρ a.val) then 1 else 2 := by
    rw [← hlay.deg_eq v, ← deg_ends (hL.matching a hp) v]
    have h1 : (ρ (a.val + 1)).neighborSet v ⊆ (X a.val).neighborSet v := fun w hw => hL.le a hp hw
    exact Set.ncard_sdiff_add_ncard_of_subset h1 (Set.toFinite _)
  rw [hdeg]
  by_cases hB : v ∈ K.all
  · -- positions of contacts
    have hn : ∀ j ≤ i, v ∉ ends (ρ j) := fun j hj h => Finset.disjoint_left.mp (hL.disj j hj) h hB
    have hn1 := hn a.val hp.le
    have hn2 := hn (a.val + 1) hp
    have hU : U = {b : Fin n | b.val < i ∧ v ∈ K.C a b} := by
      ext b
      constructor
      · rintro ⟨h1, h2 | ⟨_, h2⟩ | ⟨_, h2⟩⟩
        · exact ⟨h1, h2⟩
        · exact absurd h2 (hn b.val h1.le)
        · exact absurd h2 hn1
      · exact fun h => ⟨h.1, Or.inl h.2⟩
    by_cases hH : v ∈ K.holes a
    · obtain ⟨b, hb⟩ := K.mem_holes.mp hH
      rw [ite_eq_right hn2, ite_eq_left (mem_union_left _ hH)] at hS
      by_cases hbi : b.val < i
      · have h1 : U = {b} := by
          rw [hU]
          ext b'
          exact ⟨fun h => K.partner h.2 hb, fun h => by rw [Set.mem_singleton_iff.mp h]; exact ⟨hbi, hb⟩⟩
        have h2 : ¬ K.pend ρ i (v, a) := by
          rintro ⟨_, ⟨b', h3, h4⟩ | ⟨h3, h4⟩⟩
          · have := K.partner h4 hb
            rw [this] at h3
            omega
          · exact hn i le_rfl h4
        rw [h1, Set.ncard_singleton, ite_eq_right h2]
        omega
      · have h1 : U = ∅ := by
          rw [hU, Set.eq_empty_iff_forall_notMem]
          rintro b' ⟨h3, h4⟩
          rw [K.partner h4 hb] at h3
          exact hbi h3
        have h2 : K.pend ρ i (v, a) := ⟨hp, Or.inl ⟨b, not_lt.mp hbi, hb⟩⟩
        rw [h1, Set.ncard_empty, ite_eq_left h2]
        omega
    · rw [ite_eq_right hn2, ite_eq_right (by rw [mem_union, not_or]; exact ⟨hH, hn1⟩)] at hS
      have h1 : U = ∅ := by
        rw [hU, Set.eq_empty_iff_forall_notMem]
        rintro b' ⟨_, h4⟩
        exact hH (K.mem_holes.mpr ⟨b', h4⟩)
      have h2 : ¬ K.pend ρ i (v, a) := by
        rintro ⟨_, ⟨b', _, h4⟩ | ⟨_, h4⟩⟩
        · exact hH (K.mem_holes.mpr ⟨b', h4⟩)
        · exact hn i le_rfl h4
      rw [h1, Set.ncard_empty, ite_eq_right h2]
      omega
  · -- the other positions
    have hC : ∀ a b : Fin n, v ∉ K.C a b := fun a b h => hB (K.mem_all h)
    have hH : v ∉ K.holes a := fun h => by
      obtain ⟨b, hb⟩ := K.mem_holes.mp h
      exact hC a b hb
    have hU : U.ncard + (if K.pend ρ i (v, a) then 1 else 0) =
        (if v ∈ ends (ρ a.val) then 1 else 0) + (if v ∈ ends (ρ (a.val + 1)) then 1 else 0) := by
      set U₁ := {b : Fin n | b.val < i ∧ b.val = a.val + 1 ∧ v ∈ ends (ρ b.val)}
      set U₂ := {b : Fin n | b.val < i ∧ a.val = b.val + 1 ∧ v ∈ ends (ρ a.val)}
      have h1 : U = U₁ ∪ U₂ := by
        ext b
        constructor
        · rintro ⟨h1, h2 | h2 | h2⟩
          · exact absurd h2 (hC a b)
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, Or.inr (Or.inl h2)⟩
          · exact ⟨h1, Or.inr (Or.inr h2)⟩
      have h2 : Disjoint U₁ U₂ := by
        rw [Set.disjoint_left]
        rintro b ⟨_, h3, _⟩ ⟨_, h4, _⟩
        omega
      rw [h1, Set.ncard_union_eq h2 (Set.toFinite _) (Set.toFinite _)]
      have h3 : U₂.ncard = if v ∈ ends (ρ a.val) then 1 else 0 := by
        split
        · next h =>
          have ha0 : a.val ≠ 0 := by
            intro h0
            rw [h0, hL.zero, ends_bot] at h
            exact notMem_empty _ h
          have : U₂ = {(⟨a.val - 1, by omega⟩ : Fin n)} := by
            ext b
            rw [Set.mem_singleton_iff, Fin.ext_iff]
            constructor
            · rintro ⟨_, h4, _⟩
              simp only
              omega
            · intro h4
              simp only at h4
              exact ⟨by omega, by omega, h⟩
          rw [this, Set.ncard_singleton]
        · next h =>
          rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
          exact fun b hb => h hb.2.2
      have h4 : U₁.ncard + (if K.pend ρ i (v, a) then 1 else 0) = if v ∈ ends (ρ (a.val + 1)) then 1 else 0 := by
        by_cases hai : a.val + 1 < i
        · have h5 : ¬ K.pend ρ i (v, a) := by
            rintro ⟨_, ⟨b', _, h6⟩ | ⟨h6, _⟩⟩
            · exact hC _ _ h6
            · simp only at h6; omega
          rw [ite_eq_right h5, add_zero]
          split
          · next h =>
            have : U₁ = {(⟨a.val + 1, by omega⟩ : Fin n)} := by
              ext b
              rw [Set.mem_singleton_iff, Fin.ext_iff]
              constructor
              · exact fun h4 => h4.2.1
              · intro h4
                simp only at h4
                exact ⟨by omega, h4, by rw [h4]; exact h⟩
            rw [this, Set.ncard_singleton]
          · next h =>
            rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
            exact fun b hb => h (hb.2.1 ▸ hb.2.2)
        · have hai' : a.val + 1 = i := by omega
          have h5 : U₁ = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro b ⟨h6, h7, _⟩
            omega
          rw [h5, Set.ncard_empty, zero_add]
          congr 1
          rw [eq_iff_iff]
          constructor
          · rintro ⟨_, ⟨b', _, h6⟩ | ⟨_, h6⟩⟩
            · exact absurd h6 (hC _ _)
            · rw [hai']; exact h6
          · intro h6
            exact ⟨hp, Or.inr ⟨hai', by rw [← hai']; exact h6⟩⟩
      omega
    have h5 : (v ∈ K.holes a ∪ ends (ρ a.val)) ↔ v ∈ ends (ρ a.val) := by
      rw [mem_union]
      exact or_iff_right hH
    simp only [h5] at hS
    by_cases h6 : v ∈ ends (ρ a.val)
    · rw [ite_eq_left h6] at hS hU
      omega
    · rw [ite_eq_right h6] at hS hU
      omega

end Cont

end GrayFine.Glue
