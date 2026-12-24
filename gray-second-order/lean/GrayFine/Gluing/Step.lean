module

public import GrayFine.Gluing.Layers

/-!
# One more ordinary layer

We maintain the invariant: every component of `gr i` has a pending vertex, and the two ends of an edge of `ρ i` are in the same component.
By the count of the degrees, a component then has exactly two pending vertices.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V)
open scoped Classical

noncomputable section

namespace GrayFine.Glue

namespace Cont

variable {d n : ℕ} (K : Cont d n) (X ρ : ℕ → SimpleGraph (V d))

/-- The vertex `h` of layer `a` has a pending edge to layer `i`. -/
def hook (i : ℕ) (hi : i < n) (a : Fin n) (h : V d) : Prop :=
  a.val < i ∧ (h ∈ K.C a ⟨i, hi⟩ ∨ (a.val + 1 = i ∧ h ∈ ends (ρ i)))

/-- The pairing of the holes of layer `i`: two holes are paired if their contacts lead to the same component. -/
def pairs (i : ℕ) (hi : i < n) : SimpleGraph (V d) where
  Adj h h' := h ≠ h' ∧ ∃ a a' : Fin n, a.val < i ∧ a'.val < i ∧ h ∈ K.C a ⟨i, hi⟩ ∧ h' ∈ K.C a' ⟨i, hi⟩ ∧
    (K.gr X ρ i).Reachable (h, a) (h', a')
  symm := ⟨fun _ _ ⟨h1, a, a', h2, h3, h4, h5, h6⟩ => ⟨h1.symm, a', a, h3, h2, h5, h4, h6.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The invariant. -/
structure Inv (i : ℕ) : Prop where
  free : ∀ p : V d × Fin n, p.2.val < i → ∃ q, K.pend ρ i q ∧ (K.gr X ρ i).Reachable p q
  link : ∀ a : Fin n, a.val + 1 = i → ∀ u v, (ρ i).Adj u v → (K.gr X ρ i).Reachable (u, a) (v, a)

variable {K X ρ} {i : ℕ}

lemma reach_lt {p q : V d × Fin n} (hp : p.2.val < i) (h : (K.gr X ρ i).Reachable p q) : q.2.val < i := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hp
  | cons hab _ ih => exact ih hab.2.1

/-- A component has exactly two pending vertices. -/
lemma two_pend (hi : i ≤ n) (hL : K.Loc X ρ i) {p : V d × Fin n} (hp : K.pend ρ i p) :
    ∃ q, q ≠ p ∧ K.pend ρ i q ∧ (K.gr X ρ i).Reachable p q ∧
      ∀ r, K.pend ρ i r → (K.gr X ρ i).Reachable p r → r = p ∨ r = q :=
  two_marks (K.pend ρ i) p (fun q hq => deg_gr hi hL q (reach_lt hp.1 hq)) hp

variable (hi : i < n)

lemma hook_pend {a : Fin n} {h : V d} (hh : K.hook ρ i hi a h) : K.pend ρ i (h, a) := by
  refine ⟨hh.1, ?_⟩
  rcases hh.2 with h1 | h1
  · exact Or.inl ⟨⟨i, hi⟩, le_rfl, h1⟩
  · exact Or.inr h1

lemma pend_cases {p : V d × Fin n} (hp : K.pend ρ i p) : K.hook ρ i hi p.2 p.1 ∨ K.pend ρ (i + 1) p := by
  obtain ⟨h0, ⟨b, h1, h2⟩ | h1⟩ := hp
  · rcases Nat.lt_or_ge i b.val with h3 | h3
    · exact Or.inr ⟨by omega, Or.inl ⟨b, h3, h2⟩⟩
    · have : b = ⟨i, hi⟩ := Fin.ext (by simp only; omega)
      exact Or.inl ⟨h0, Or.inl (this ▸ h2)⟩
  · exact Or.inl ⟨h0, Or.inr h1⟩

/-- The pairing is a partial pairing of the holes. -/
theorem pairs_pairing (hLi : K.Loc X ρ i) : Pairing (K.holes ⟨i, hi⟩) (K.pairs X ρ i hi) := by
  constructor
  · intro h
    rw [deg, Set.ncard_le_one (Set.toFinite _)]
    rintro x ⟨hx, a, a₁, h1, h2, h3, h4, h5⟩ y ⟨hy, b, b₁, k1, k2, k3, k4, k5⟩
    have hab : a = b := by
      rw [K.symm] at h3 k3
      exact K.partner h3 k3
    subst hab
    obtain ⟨q, _, _, _, hq⟩ := two_pend hi.le hLi (hook_pend hi (h := h) ⟨h1, Or.inl h3⟩)
    have e1 := (hq _ (hook_pend hi ⟨h2, Or.inl h4⟩) h5).resolve_left fun e => hx (congrArg Prod.fst e).symm
    have e2 := (hq _ (hook_pend hi ⟨k2, Or.inl k4⟩) k5).resolve_left fun e => hy (congrArg Prod.fst e).symm
    exact congrArg Prod.fst (e1.trans e2.symm)
  · intro h hh
    obtain ⟨h', _, a, _, _, _, h3, _⟩ := mem_ends'.mp hh
    rw [K.symm] at h3
    exact K.mem_holes.mpr ⟨a, h3⟩

section Facts
variable (hL : K.Loc X ρ (i + 1))
include hL

lemma loc_mono : K.Loc X ρ i where
  zero := hL.zero
  layer a ha := hL.layer a (by omega)
  le a ha := hL.le a (by omega)
  matching a ha := hL.matching a (by omega)
  disj a ha := hL.disj a (by omega)

lemma hook_unique {a a' : Fin n} {h : V d} (h1 : K.hook ρ i hi a h) (h2 : K.hook ρ i hi a' h) : a = a' := by
  have hdis := hL.disj i (by omega)
  rcases h1.2 with h3 | ⟨h3, h4⟩ <;> rcases h2.2 with h5 | ⟨h5, h6⟩
  · rw [K.symm] at h3 h5
    exact K.partner h3 h5
  · exact absurd (K.mem_all h3) (Finset.disjoint_left.mp hdis h6)
  · exact absurd (K.mem_all h5) (Finset.disjoint_left.mp hdis h4)
  · exact Fin.ext (by omega)

/-- An old vertex that is still pending is not hooked to layer `i`. -/
lemma pend_succ {p : V d × Fin n} (hp : K.pend ρ (i + 1) p) (hlt : p.2.val < i) :
    K.pend ρ i p ∧ ¬ K.hook ρ i hi p.2 p.1 := by
  obtain ⟨_, ⟨b, h1, h2⟩ | ⟨h1, _⟩⟩ := hp
  · refine ⟨⟨hlt, Or.inl ⟨b, by omega, h2⟩⟩, ?_⟩
    rintro ⟨_, h3 | ⟨_, h3⟩⟩
    · have := K.partner h2 h3
      rw [this] at h1
      simp only at h1
      omega
    · exact Finset.disjoint_left.mp (hL.disj i (by omega)) h3 (K.mem_all h2)
  · omega

omit hL in
lemma gr_mono : K.gr X ρ i ≤ K.gr X ρ (i + 1) := fun _ _ h => ⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2⟩

omit hL in
lemma gr_old {p q : V d × Fin n} (h : (K.gr X ρ (i + 1)).Adj p q) (hp : p.2.val < i) (hq : q.2.val < i) :
    (K.gr X ρ i).Adj p q := ⟨hp, hq, h.2.2⟩

omit hL in
lemma hook_adj {a : Fin n} {h : V d} (hh : K.hook ρ i hi a h) : (K.gr X ρ (i + 1)).Adj (h, a) (h, ⟨i, hi⟩) := by
  refine ⟨by have := hh.1; simp only; omega, by simp, Or.inr ⟨rfl, ?_⟩⟩
  rcases hh.2 with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)

omit hL in
lemma adj_hook {a : Fin n} {h h' : V d} (ha : a.val < i) (hh : (K.gr X ρ (i + 1)).Adj (h, a) (h', ⟨i, hi⟩)) :
    h' = h ∧ K.hook ρ i hi a h := by
  obtain ⟨_, _, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ := hh
  · have := congrArg Fin.val h1
    simp only at this
    omega
  · refine ⟨h1.symm, ha, ?_⟩
    rcases h2 with h2 | ⟨h2, h3⟩ | ⟨h2, _⟩
    · exact Or.inl h2
    · exact Or.inr ⟨h2.symm, h3⟩
    · simp only at h2; omega

variable (hI : K.Inv X ρ i)
include hI

/-- Hooked vertices of the same component give an edge of the pairing or of `ρ i`. -/
lemma pair_adj {a a' : Fin n} {h h' : V d} (h1 : K.hook ρ i hi a h) (h2 : K.hook ρ i hi a' h')
    (hr : (K.gr X ρ i).Reachable (h, a) (h', a')) (hne : h ≠ h') : (ρ i ⊔ K.pairs X ρ i hi).Adj h h' := by
  have hLi := loc_mono hL
  have key : ∀ {a a' : Fin n} {h h' : V d}, K.hook ρ i hi a h → K.hook ρ i hi a' h' →
      (K.gr X ρ i).Reachable (h, a) (h', a') → h ≠ h' → a.val + 1 = i → h ∈ ends (ρ i) → (ρ i).Adj h h' := by
    intro a a' h h' h1 h2 hr hne h3 h4
    obtain ⟨u, hu⟩ := mem_ends'.mp h4
    have hru := hI.link a h3 h u hu
    have hpu : K.pend ρ i (u, a) := ⟨h1.1, Or.inr ⟨h3, mem_ends'.mpr ⟨h, hu.symm⟩⟩⟩
    obtain ⟨q, _, _, _, hq⟩ := two_pend hi.le hLi (hook_pend hi h1)
    have e1 : (u, a) = q := (hq _ hpu hru).resolve_left fun e => hu.ne (congrArg Prod.fst e).symm
    have e2 : (h', a') = q := (hq _ (hook_pend hi h2) hr).resolve_left fun e => hne (congrArg Prod.fst e).symm
    have e3 : u = h' := congrArg Prod.fst (e1.trans e2.symm)
    exact e3 ▸ hu
  rcases h1.2 with h3 | ⟨h3, h4⟩
  · rcases h2.2 with h5 | ⟨h5, h6⟩
    · exact Or.inr ⟨hne, a, a', h1.1, h2.1, h3, h5, hr⟩
    · exact Or.inl (key h2 h1 hr.symm hne.symm h5 h6).symm
  · exact Or.inl (key h1 h2 hr hne h3 h4)

lemma adj_pair {h h' : V d} (hh : (ρ i ⊔ K.pairs X ρ i hi).Adj h h') :
    ∃ a a' : Fin n, K.hook ρ i hi a h ∧ K.hook ρ i hi a' h' ∧ (K.gr X ρ i).Reachable (h, a) (h', a') := by
  rcases hh with hh | ⟨_, a, a', h1, h2, h3, h4, h5⟩
  · have hi0 : i ≠ 0 := by
      rintro rfl
      rw [hL.zero] at hh
      exact hh
    let a : Fin n := ⟨i - 1, by omega⟩
    have ha : a.val + 1 = i := by simp only [a]; omega
    exact ⟨a, a, ⟨by omega, Or.inr ⟨ha, mem_ends'.mpr ⟨h', hh⟩⟩⟩, ⟨by omega, Or.inr ⟨ha, mem_ends'.mpr ⟨h, hh.symm⟩⟩⟩,
      hI.link a ha h h' hh⟩
  · exact ⟨a, a', ⟨h1, Or.inl h3⟩, ⟨h2, Or.inl h4⟩, h5⟩

/-- The graph `Y` of the layer. -/
abbrev yy (K : Cont d n) (X ρ : ℕ → SimpleGraph (V d)) (i : ℕ) (hi : i < n) : SimpleGraph (V d) :=
  X i ⊔ ρ i ⊔ K.pairs X ρ i hi

omit hL hI in
lemma yy_adj {h h' : V d} : (yy K X ρ i hi).Adj h h' ↔ (X i).Adj h h' ∨ (ρ i ⊔ K.pairs X ρ i hi).Adj h h' := by
  simp only [yy, sup_adj, or_assoc]

omit hI in
/-- A vertex of the layer has one horizontal edge if it is a hole or an end of `ρ i`. -/
lemma second_nbr {h : V d} (hh : h ∈ K.holes ⟨i, hi⟩ ∪ ends (ρ i)) (h2 : deg (yy K X ρ i hi) h = 2) :
    ∃ h', (ρ i ⊔ K.pairs X ρ i hi).Adj h h' := by
  by_contra hno
  push Not at hno
  have h1 : (yy K X ρ i hi).neighborSet h = (X i).neighborSet h := by
    ext w
    exact ⟨fun hw => ((yy_adj hi).mp hw).resolve_right (hno w), fun hw => (yy_adj hi).mpr (Or.inl hw)⟩
  have h3 := (hL.layer ⟨i, hi⟩ (by simp)).deg_eq h
  simp only at h3
  rw [ite_eq_left hh, deg, ← h1, ← deg, h2] at h3
  omega

/-- The part of the new graph that belongs to a cycle of the layer. -/
def zone (K : Cont d n) (X ρ : ℕ → SimpleGraph (V d)) (i : ℕ) (hi : i < n) (c : Set (V d)) (p : V d × Fin n) : Prop :=
  (p.2 = ⟨i, hi⟩ ∧ p.1 ∈ c) ∨ (p.2.val < i ∧ ∃ a h, h ∈ c ∧ K.hook ρ i hi a h ∧ (K.gr X ρ i).Reachable p (h, a))

lemma zone_adj {c : (yy K X ρ i hi).ConnectedComponent} {p q : V d × Fin n} (hp : zone K X ρ i hi c.supp p)
    (h : (K.gr X ρ (i + 1)).Adj p q) : zone K X ρ i hi c.supp q := by
  have hsupp {u w : V d} (hu : u ∈ c.supp) (hw : (yy K X ρ i hi).Adj u w) : w ∈ c.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hu ⊢
    rw [← hu]
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm
  obtain ⟨u, a⟩ := p
  obtain ⟨w, b⟩ := q
  have hb : b.val < i + 1 := h.2.1
  rcases hp with ⟨h1, h2⟩ | ⟨h1, a', h0, h2, h3, h4⟩
  · simp only at h1 h2
    subst h1
    rcases Nat.lt_or_ge b.val i with hbi | hbi
    · obtain ⟨rfl, h5⟩ := adj_hook hi hbi h.symm
      exact Or.inr ⟨hbi, b, u, h2, h5, Reachable.refl _⟩
    · have hbe : b = ⟨i, hi⟩ := Fin.ext (by simp only; omega)
      subst hbe
      obtain ⟨_, _, ⟨_, h5, _⟩ | ⟨_, h5⟩⟩ := h
      · exact Or.inl ⟨rfl, hsupp h2 ((yy_adj hi).mpr (Or.inl h5))⟩
      · exact absurd rfl (K.vert_ne ρ h5)
  · simp only at h1
    rcases Nat.lt_or_ge b.val i with hbi | hbi
    · exact Or.inr ⟨hbi, a', h0, h2, h3, (gr_old h h1 hbi).symm.reachable.trans h4⟩
    · have hbe : b = ⟨i, hi⟩ := Fin.ext (by simp only; omega)
      subst hbe
      obtain ⟨rfl, h5⟩ := adj_hook hi h1 h
      by_cases he : w = h0
      · subst he
        exact Or.inl ⟨rfl, h2⟩
      · exact Or.inl ⟨rfl, hsupp h2 ((yy_adj hi).mpr (Or.inr (pair_adj hi hL hI h3 h5 h4.symm fun e => he e.symm)))⟩

lemma zone_reach {c : (yy K X ρ i hi).ConnectedComponent} {p q : V d × Fin n} (hp : zone K X ρ i hi c.supp p)
    (h : (K.gr X ρ (i + 1)).Reachable p q) : zone K X ρ i hi c.supp q := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hp
  | cons hab _ ih => exact ih (zone_adj hi hL hI hp hab)

/-- In the zone of a cycle, only the ends of the opened edge are pending. -/
lemma zone_pend {c : (yy K X ρ i hi).ConnectedComponent} (hc : Closed (yy K X ρ i hi) c) {p : V d × Fin n}
    (hp : zone K X ρ i hi c.supp p) (hpp : K.pend ρ (i + 1) p) :
    p.2 = ⟨i, hi⟩ ∧ p.1 ∈ c.supp ∧ p.1 ∈ ends (ρ (i + 1)) := by
  have hLi := loc_mono hL
  rcases hp with ⟨h1, h2⟩ | ⟨h1, a, h, h2, h3, h4⟩
  · refine ⟨h1, h2, ?_⟩
    obtain ⟨_, ⟨b, h5, h6⟩ | ⟨_, h5⟩⟩ := hpp
    · exfalso
      rw [h1] at h6
      obtain ⟨h', hh'⟩ := second_nbr hi hL (mem_union_left _ (K.mem_holes.mpr ⟨b, h6⟩)) (hc _ h2)
      obtain ⟨a₁, _, h7, _, _⟩ := adj_pair hi hL hI hh'
      rcases h7.2 with h8 | ⟨_, h8⟩
      · rw [K.symm] at h8
        have h9 := K.partner h6 h8
        have := h7.1
        rw [← h9] at this
        omega
      · exact Finset.disjoint_left.mp (hL.disj i (by omega)) h8 (K.mem_all h6)
    · exact h5
  · exfalso
    obtain ⟨h5, h6⟩ := pend_succ hi hL hpp h1
    have hmem : h ∈ K.holes ⟨i, hi⟩ ∪ ends (ρ i) := by
      rcases h3.2 with h7 | ⟨_, h7⟩
      · rw [K.symm] at h7
        exact mem_union_left _ (K.mem_holes.mpr ⟨a, h7⟩)
      · exact mem_union_right _ h7
    obtain ⟨h', hh'⟩ := second_nbr hi hL hmem (hc _ h2)
    obtain ⟨a₁, a', k1, k2, k3⟩ := adj_pair hi hL hI hh'
    have ha : a₁ = a := hook_unique hi hL k1 h3
    subst ha
    obtain ⟨q, _, _, _, hq⟩ := two_pend hi.le hLi (hook_pend hi h3)
    have e1 : p = q := (hq _ h5 h4.symm).resolve_left fun e => h6 (by rw [e]; exact h3)
    have e2 : (h', a') = q := (hq _ (hook_pend hi k2) k3).resolve_left fun e => hh'.ne (congrArg Prod.fst e).symm
    exact h6 (by rw [e1, ← e2]; exact k2)

variable (hO : Opens (yy K X ρ i hi) (X i) (ρ (i + 1)))
include hO

/-- **One more layer.** -/
theorem inv_succ : K.Inv X ρ (i + 1) := by
  have hLi := loc_mono hL
  constructor
  · -- every component has a pending vertex
    intro p hp
    by_contra hno
    push Not at hno
    -- a vertex of layer `i` in this component
    obtain ⟨w, hw⟩ : ∃ w, (K.gr X ρ (i + 1)).Reachable p (w, ⟨i, hi⟩) := by
      rcases Nat.lt_or_ge p.2.val i with h1 | h1
      · obtain ⟨q, hq, hpq⟩ := hI.free p h1
        rcases pend_cases hi hq with h2 | h2
        · exact ⟨q.1, (hpq.mono gr_mono).trans (hook_adj hi h2).reachable⟩
        · exact absurd (hpq.mono gr_mono) (hno q h2)
      · refine ⟨p.1, ?_⟩
        have : p = (p.1, ⟨i, hi⟩) := Prod.ext rfl (Fin.ext (by simp only; omega))
        rw [← this]
    set c := (yy K X ρ i hi).connectedComponentMk w
    -- the whole component of `w` in the layer
    have hall : ∀ w', (yy K X ρ i hi).Reachable w w' → (K.gr X ρ (i + 1)).Reachable p (w', ⟨i, hi⟩) := by
      intro w' hw'
      obtain ⟨wk⟩ := hw'
      clear_value c
      induction wk with
      | nil => exact hw
      | @cons x y z hxy _ ih =>
        refine ih ?_
        rcases (yy_adj hi).mp hxy with h1 | h1
        · refine hw.trans (Adj.reachable ⟨by simp, by simp, Or.inl ⟨rfl, h1, fun h2 => ?_⟩⟩)
          exact hno (x, ⟨i, hi⟩) ⟨by simp, Or.inr ⟨rfl, mem_ends'.mpr ⟨y, h2⟩⟩⟩ hw
        · obtain ⟨a, a', k1, k2, k3⟩ := adj_pair hi hL hI h1
          exact ((hw.trans (hook_adj hi k1).symm.reachable).trans (k3.mono gr_mono)).trans (hook_adj hi k2).reachable
    have hcl : Closed (yy K X ρ i hi) c := by
      intro w' hw'
      have hrw : (yy K X ρ i hi).Reachable w w' := (ConnectedComponent.exact hw').symm
      have hr := hall w' hrw
      have hnp : ¬ K.pend ρ (i + 1) (w', ⟨i, hi⟩) := fun h => hno _ h hr
      have hlay := hL.layer ⟨i, hi⟩ (by simp)
      have hdegX := hlay.deg_eq w'
      simp only at hdegX
      have hpair := pairs_pairing hi hLi
      have hdisj2 : Disjoint (ends (ρ i)) K.all := hL.disj i (by omega)
      -- the degree in the matching
      set M := ρ i ⊔ K.pairs X ρ i hi
      have hMle : ∀ x y, M.Adj w' x → M.Adj w' y → x = y := by
        have hρ1 : ∀ v, deg (ρ i) v ≤ 1 := by
          intro v
          rcases Nat.eq_zero_or_pos i with h0 | h0
          · have : ρ i = ⊥ := by rw [h0]; exact hL.zero
            rw [this, deg]
            simp
          · have := hL.matching ⟨i - 1, by omega⟩ (by simp only; omega) v
            simp only at this
            rwa [Nat.sub_add_cancel h0] at this
        have hBp : ∀ {x}, (K.pairs X ρ i hi).Adj w' x → w' ∈ K.all := by
          intro x hx
          obtain ⟨b, hb⟩ := K.mem_holes.mp (hpair.sub (mem_ends'.mpr ⟨x, hx⟩))
          exact K.mem_all hb
        intro x y hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (Set.ncard_le_one (Set.toFinite _)).mp (hρ1 w') x hx y hy
        · exact absurd (hBp hy) (Finset.disjoint_left.mp hdisj2 (mem_ends'.mpr ⟨x, hx⟩))
        · exact absurd (hBp hx) (Finset.disjoint_left.mp hdisj2 (mem_ends'.mpr ⟨y, hy⟩))
        · exact (Set.ncard_le_one (Set.toFinite _)).mp (hpair.matching w') x hx y hy
      have hMmem : ∀ x, M.Adj w' x → w' ∈ K.holes ⟨i, hi⟩ ∪ ends (ρ i) := by
        rintro x (hx | hx)
        · exact mem_union_right _ (mem_ends'.mpr ⟨x, hx⟩)
        · exact mem_union_left _ (hpair.sub (mem_ends'.mpr ⟨x, hx⟩))
      by_cases hmem : w' ∈ K.holes ⟨i, hi⟩ ∪ ends (ρ i)
      · rw [ite_eq_left hmem] at hdegX
        -- there is a jump
        obtain ⟨x, hx⟩ : ∃ x, M.Adj w' x := by
          rcases mem_union.mp hmem with h1 | h1
          · obtain ⟨b, hb⟩ := K.mem_holes.mp h1
            have hbi : b.val < i := by
              by_contra hge
              have hne : b.val ≠ i := fun he => K.ne hb (Fin.ext he.symm)
              exact hnp ⟨by simp, Or.inl ⟨b, by omega, hb⟩⟩
            have hk : K.hook ρ i hi b w' := ⟨hbi, Or.inl (K.symm _ _ ▸ hb)⟩
            obtain ⟨q, hq1, hq2, hq3, _⟩ := two_pend hi.le hLi (hook_pend hi hk)
            have hq4 : K.hook ρ i hi q.2 q.1 := by
              refine (pend_cases hi hq2).resolve_right fun h2 => hno q h2 ?_
              exact (hr.trans (hook_adj hi hk).symm.reachable).trans (hq3.mono gr_mono)
            refine ⟨q.1, pair_adj hi hL hI hk hq4 hq3 fun he => hq1 ?_⟩
            have : K.hook ρ i hi q.2 w' := by rw [he]; exact hq4
            exact Prod.ext he.symm (hook_unique hi hL this hk)
          · obtain ⟨x, hx⟩ := mem_ends'.mp h1
            exact ⟨x, Or.inl hx⟩
        have h1 : (yy K X ρ i hi).neighborSet w' = (X i).neighborSet w' ∪ {x} := by
          ext y
          change (yy K X ρ i hi).Adj w' y ↔ (X i).Adj w' y ∨ y = x
          rw [yy_adj]
          exact or_congr_right ⟨fun h => hMle y x h hx, fun h => h ▸ hx⟩
        have h2 : Disjoint ((X i).neighborSet w') {x} := by
          rw [Set.disjoint_singleton_right]
          intro h3
          rcases hx with hx | hx
          · exact hlay.disj w' x h3 hx
          · refine hlay.notB w' x h3 ⟨?_, ?_⟩
            · obtain ⟨b, hb⟩ := K.mem_holes.mp (hpair.sub (mem_ends'.mpr ⟨x, hx⟩))
              exact K.mem_all hb
            · obtain ⟨b, hb⟩ := K.mem_holes.mp (hpair.sub (mem_ends'.mpr ⟨w', hx.symm⟩))
              exact K.mem_all hb
        rw [deg, h1, Set.ncard_union_eq h2 (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton, ← deg, hdegX]
      · rw [ite_eq_right hmem] at hdegX
        have h1 : (yy K X ρ i hi).neighborSet w' = (X i).neighborSet w' := by
          ext y
          exact ⟨fun h => ((yy_adj hi).mp h).resolve_right fun h2 => hmem (hMmem y h2), fun h => (yy_adj hi).mpr (Or.inl h)⟩
        rw [deg, h1, ← deg, hdegX]
    obtain ⟨e, ⟨he, hec⟩, _⟩ := hO.one c hcl
    induction e with | _ u v
    have hu : u ∈ c.supp := hec u (Sym2.mem_mk_left u v)
    refine hno (u, ⟨i, hi⟩) ⟨by simp, Or.inr ⟨rfl, mem_ends'.mpr ⟨v, he⟩⟩⟩ (hall u (ConnectedComponent.exact hu).symm)
  · -- the ends of an opened edge
    intro a ha u v huv
    have hae : a = ⟨i, hi⟩ := Fin.ext (by simp only; omega)
    subst hae
    set c := (yy K X ρ i hi).connectedComponentMk u
    have hc := hO.closed u v huv
    have hu : u ∈ c.supp := rfl
    have hXuv : (yy K X ρ i hi).Adj u v := (yy_adj hi).mpr (Or.inl (hO.le huv))
    have hv : v ∈ c.supp := (ConnectedComponent.connectedComponentMk_eq_of_adj hXuv).symm
    have hpu : K.pend ρ (i + 1) (u, ⟨i, hi⟩) := ⟨by simp, Or.inr ⟨rfl, mem_ends'.mpr ⟨v, huv⟩⟩⟩
    obtain ⟨q, hq1, hq2, hq3, _⟩ := two_pend (by omega) hL hpu
    have hz := zone_reach hi hL hI (c := c) (Or.inl ⟨rfl, hu⟩) hq3
    obtain ⟨h1, h2, h3⟩ := zone_pend hi hL hI hc hz hq2
    obtain ⟨x, hx⟩ := mem_ends'.mp h3
    have hxc : x ∈ c.supp := by
      rw [ConnectedComponent.mem_supp_iff] at h2 ⊢
      exact (ConnectedComponent.connectedComponentMk_eq_of_adj ((yy_adj hi).mpr (Or.inl (hO.le hx)))).symm.trans h2
    have hin {x y : V d} (hx : x ∈ c.supp) (hy : y ∈ c.supp) : ∀ z ∈ s(x, y), z ∈ c.supp := by
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    have h4 : s(q.1, x) = s(u, v) := (hO.one c hc).unique ⟨hx, hin h2 hxc⟩ ⟨huv, hin hu hv⟩
    have h5 : q = (v, ⟨i, hi⟩) := by
      rcases Sym2.eq_iff.mp h4 with ⟨h6, _⟩ | ⟨h6, _⟩
      · exact absurd (Prod.ext h6 h1) hq1
      · exact Prod.ext h6 h1
    rw [← h5]
    exact hq3

end Facts

/-! ### Changing the later layers -/

section Congr
variable {X' ρ' : ℕ → SimpleGraph (V d)} (hX : ∀ a < i, X a = X' a) (hρ : ∀ a ≤ i, ρ a = ρ' a)
include hX hρ

lemma gr_congr : K.gr X ρ i = K.gr X' ρ' i := by
  ext p q
  have key : ∀ {X X' ρ ρ' : ℕ → SimpleGraph (V d)}, (∀ a < i, X a = X' a) → (∀ a ≤ i, ρ a = ρ' a) →
      (K.gr X ρ i).Adj p q → (K.gr X' ρ' i).Adj p q := by
    rintro X X' ρ ρ' hX hρ ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rcases h3 with ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
    · rw [hX _ h1] at h4
      rw [hρ _ h1] at h5
      exact Or.inl ⟨h3, h4, h5⟩
    · refine Or.inr ⟨h3, ?_⟩
      unfold vert at h4 ⊢
      rwa [hρ _ h1.le, hρ _ h2.le] at h4
  exact ⟨key hX hρ, key (fun a ha => (hX a ha).symm) fun a ha => (hρ a ha).symm⟩

lemma loc_congr (h : K.Loc X ρ i) : K.Loc X' ρ' i where
  zero := (hρ 0 (Nat.zero_le _)) ▸ h.zero
  layer a ha := by
    have := h.layer a ha
    rwa [hX _ ha, hρ _ ha.le] at this
  le a ha := by
    have := h.le a ha
    rwa [hX _ ha, hρ _ ha] at this
  matching a ha := by
    have := h.matching a ha
    rwa [hρ _ ha] at this
  disj a ha := by
    have := h.disj a ha
    rwa [hρ _ ha] at this

lemma inv_congr (h : K.Inv X ρ i) : K.Inv X' ρ' i := by
  have hp : ∀ q, K.pend ρ i q → K.pend ρ' i q := by
    rintro q ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rwa [hρ i le_rfl] at h2
  constructor
  · intro p hlt
    obtain ⟨q, h1, h2⟩ := h.free p hlt
    exact ⟨q, hp q h1, gr_congr hX hρ ▸ h2⟩
  · intro a ha u v huv
    rw [← hρ i le_rfl] at huv
    exact gr_congr hX hρ ▸ h.link a ha u v huv

omit hi in
lemma pairs_congr (hi : i < n) : K.pairs X ρ i hi = K.pairs X' ρ' i hi := by
  unfold pairs
  simp only [gr_congr hX hρ]

end Congr

lemma inv_zero : K.Inv X ρ 0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.succ_ne_zero _)⟩

end Cont

end GrayFine.Glue
