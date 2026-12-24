module

public import GrayFine.Gluing.Step

/-!
# The final layers, and the decoding

The last four layers form a square, numbered by `V 2`. They carry a Hamilton cycle that contains the copy of `ρ n` in the layer `a₀`. Every
edge of this copy is replaced by the path that it represents. The result is a connected graph of degree two, and it determines all the
choices if the matchings `ρ` are known.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V)
open Splicing (hamCycleSet)
open scoped Classical

noncomputable section

namespace GrayFine.Glue

namespace Cont

variable {d n : ℕ} (K : Cont d n) (X ρ : ℕ → SimpleGraph (V d)) (a₀ : V 2) (F : SimpleGraph (V d × V 2))

/-- All layers. -/
abbrev Lay (n : ℕ) := Fin n ⊕ V 2

/-- Adjacency in the final graph. -/
def fadj : V d × Lay n → V d × Lay n → Prop
  | (u, .inl a), (w, .inl b) => (K.gr X ρ n).Adj (u, a) (w, b)
  | (u, .inl a), (w, .inr s) => a.val + 1 = n ∧ s = a₀ ∧ u = w ∧ u ∈ ends (ρ n)
  | (u, .inr s), (w, .inl a) => a.val + 1 = n ∧ s = a₀ ∧ w = u ∧ w ∈ ends (ρ n)
  | (u, .inr s), (w, .inr t) => F.Adj (u, s) (w, t) ∧ ¬ (s = a₀ ∧ t = a₀ ∧ (ρ n).Adj u w)

/-- The final graph. -/
def fin : SimpleGraph (V d × Lay n) where
  Adj := K.fadj X ρ a₀ F
  symm := ⟨fun p q h => by
    obtain ⟨u, a | s⟩ := p <;> obtain ⟨w, b | t⟩ := q
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, fun h' => h.2 ⟨h'.2.1, h'.1, h'.2.2.symm⟩⟩⟩
  loopless := ⟨fun p h => by
    obtain ⟨u, a | s⟩ := p
    · exact SimpleGraph.Adj.ne h rfl
    · exact h.1.ne rfl⟩

variable {K X ρ a₀ F}

lemma pend_last {p : V d × Fin n} : K.pend ρ n p ↔ p.2.val + 1 = n ∧ p.1 ∈ ends (ρ n) := by
  constructor
  · rintro ⟨_, ⟨b, h1, _⟩ | h⟩
    · have := b.isLt; omega
    · exact h
  · exact fun h => ⟨p.2.isLt, Or.inr h⟩

section Good
variable (hn : 0 < n) (hL : K.Loc X ρ n) (hI : K.Inv X ρ n) (hF2 : ∀ x, deg F x = 2)
  (hFR : ∀ u w, (ρ n).Adj u w → F.Adj (u, a₀) (w, a₀))
include hL

/-- The final graph has degree two. -/
theorem deg_fin (hF2 : ∀ x, deg F x = 2) (hFR : ∀ u w, (ρ n).Adj u w → F.Adj (u, a₀) (w, a₀)) (hn : 0 < n)
    (p : V d × Lay n) : deg (K.fin X ρ a₀ F) p = 2 := by
  obtain ⟨v, a | s⟩ := p
  · have h1 := deg_gr le_rfl hL (v, a) a.isLt
    by_cases hp : K.pend ρ n (v, a)
    · obtain ⟨h2, h3⟩ := pend_last.mp hp
      rw [ite_eq_left hp] at h1
      have h4 : (K.fin X ρ a₀ F).neighborSet (v, .inl a) =
          (fun q : V d × Fin n => ((q.1, .inl q.2) : V d × Lay n)) '' (K.gr X ρ n).neighborSet (v, a) ∪ {(v, .inr a₀)} := by
        ext ⟨w, b | t⟩
        · constructor
          · exact fun h => Or.inl ⟨(w, b), h, rfl⟩
          · rintro (⟨⟨w', b'⟩, h, he⟩ | h)
            · obtain ⟨rfl, h5⟩ := Prod.mk.inj he
              obtain rfl := Sum.inl.inj h5
              exact h
            · exact absurd (congrArg Prod.snd h) (by simp)
        · constructor
          · rintro ⟨_, rfl, rfl, _⟩
            exact Or.inr rfl
          · rintro (⟨_, _, he⟩ | h)
            · exact absurd (congrArg Prod.snd he) (by simp)
            · obtain ⟨rfl, h5⟩ := Prod.mk.inj h
              obtain rfl := Sum.inr.inj h5
              exact ⟨h2, rfl, rfl, h3⟩
      have h5 : Disjoint ((fun q : V d × Fin n => ((q.1, .inl q.2) : V d × Lay n)) '' (K.gr X ρ n).neighborSet (v, a)) {(v, .inr a₀)} := by
        rw [Set.disjoint_singleton_right]
        rintro ⟨_, _, he⟩
        exact absurd (congrArg Prod.snd he) (by simp)
      rw [deg, h4, Set.ncard_union_eq h5 (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton, Set.ncard_image_of_injective _ ?_]
      · exact h1
      · rintro ⟨x, y⟩ ⟨x', y'⟩ h
        obtain ⟨rfl, h6⟩ := Prod.mk.inj h
        obtain rfl := Sum.inl.inj h6
        rfl
    · rw [ite_eq_right hp, add_zero] at h1
      have h4 : (K.fin X ρ a₀ F).neighborSet (v, .inl a) =
          (fun q : V d × Fin n => ((q.1, .inl q.2) : V d × Lay n)) '' (K.gr X ρ n).neighborSet (v, a) := by
        ext ⟨w, b | t⟩
        · constructor
          · exact fun h => ⟨(w, b), h, rfl⟩
          · rintro ⟨⟨w', b'⟩, h, he⟩
            obtain ⟨rfl, h5⟩ := Prod.mk.inj he
            obtain rfl := Sum.inl.inj h5
            exact h
        · constructor
          · rintro ⟨h2, _, _, h3⟩
            exact absurd (pend_last.mpr ⟨h2, h3⟩) hp
          · rintro ⟨_, _, he⟩
            exact absurd (congrArg Prod.snd he) (by simp)
      rw [deg, h4, Set.ncard_image_of_injective _ ?_]
      · exact h1
      · rintro ⟨x, y⟩ ⟨x', y'⟩ h
        obtain ⟨rfl, h6⟩ := Prod.mk.inj h
        obtain rfl := Sum.inl.inj h6
        rfl
  · have hinj : Function.Injective fun q : V d × V 2 => ((q.1, .inr q.2) : V d × Lay n) := by
      rintro ⟨x, y⟩ ⟨x', y'⟩ h
      obtain ⟨rfl, h6⟩ := Prod.mk.inj h
      obtain rfl := Sum.inr.inj h6
      rfl
    by_cases hp : s = a₀ ∧ v ∈ ends (ρ n)
    · obtain ⟨rfl, hv⟩ := hp
      obtain ⟨u, hu⟩ := mem_ends'.mp hv
      have hmat : ∀ v, deg (ρ n) v ≤ 1 := by
        have := hL.matching ⟨n - 1, by omega⟩ (by simp only; omega)
        simpa only [Nat.sub_add_cancel hn] using this
      have huniq : ∀ w, (ρ n).Adj v w ↔ w = u := fun w =>
        ⟨fun h => (Set.ncard_le_one (Set.toFinite _)).mp (hmat v) w h u hu, fun h => h ▸ hu⟩
      let l : Fin n := ⟨n - 1, by omega⟩
      have hl : l.val + 1 = n := by simp only [l]; omega
      have h4 : (K.fin X ρ s F).neighborSet (v, .inr s) =
          (fun q : V d × V 2 => ((q.1, .inr q.2) : V d × Lay n)) '' (F.neighborSet (v, s) \ {(u, s)}) ∪ {(v, .inl l)} := by
        ext ⟨w, b | t⟩
        · constructor
          · rintro ⟨h1, _, rfl, _⟩
            refine Or.inr (Prod.ext rfl (congrArg Sum.inl (Fin.ext ?_)))
            omega
          · rintro (⟨_, _, he⟩ | h)
            · exact absurd (congrArg Prod.snd he) (by simp)
            · obtain ⟨rfl, h5⟩ := Prod.mk.inj h
              obtain rfl := Sum.inl.inj h5
              exact ⟨hl, rfl, rfl, hv⟩
        · constructor
          · rintro ⟨h1, h2⟩
            refine Or.inl ⟨(w, t), ⟨h1, fun h3 => h2 ?_⟩, rfl⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
            exact ⟨rfl, rfl, hu⟩
          · rintro (⟨⟨w', t'⟩, ⟨h1, h2⟩, he⟩ | h)
            · obtain ⟨rfl, h5⟩ := Prod.mk.inj he
              obtain rfl := Sum.inr.inj h5
              refine ⟨h1, fun h3 => h2 ?_⟩
              exact Prod.ext ((huniq _).mp h3.2.2) h3.2.1
            · exact absurd (congrArg Prod.snd h) (by simp)
      have h5 : Disjoint ((fun q : V d × V 2 => ((q.1, .inr q.2) : V d × Lay n)) '' (F.neighborSet (v, s) \ {(u, s)})) {(v, .inl l)} := by
        rw [Set.disjoint_singleton_right]
        rintro ⟨_, _, he⟩
        exact absurd (congrArg Prod.snd he) (by simp)
      have h6 : (F.neighborSet (v, s) \ {(u, s)}).ncard + 1 = 2 := by
        rw [Set.ncard_sdiff_singleton_add_one (hFR v u hu) (Set.toFinite _)]
        exact hF2 (v, s)
      rw [deg, h4, Set.ncard_union_eq h5 (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton,
        Set.ncard_image_of_injective _ hinj]
      exact h6
    · have h4 : (K.fin X ρ a₀ F).neighborSet (v, .inr s) =
          (fun q : V d × V 2 => ((q.1, .inr q.2) : V d × Lay n)) '' F.neighborSet (v, s) := by
        ext ⟨w, b | t⟩
        · constructor
          · rintro ⟨_, h1, rfl, h2⟩
            exact absurd ⟨h1, h2⟩ hp
          · rintro ⟨_, _, he⟩
            exact absurd (congrArg Prod.snd he) (by simp)
        · constructor
          · exact fun h => ⟨(w, t), h.1, rfl⟩
          · rintro ⟨⟨w', t'⟩, h1, he⟩
            obtain ⟨rfl, h5⟩ := Prod.mk.inj he
            obtain rfl := Sum.inr.inj h5
            exact ⟨h1, fun h3 => hp ⟨h3.1, mem_ends'.mpr ⟨_, h3.2.2⟩⟩⟩
      rw [deg, h4, Set.ncard_image_of_injective _ hinj]
      exact hF2 (v, s)

include hI hn in
/-- The final graph is connected. -/
theorem conn_fin (hconn : ∀ x y, F.Reachable x y) (p q : V d × Lay n) : (K.fin X ρ a₀ F).Reachable p q := by
  let l : Fin n := ⟨n - 1, by omega⟩
  have hl : l.val + 1 = n := by simp only [l]; omega
  have hold : ∀ {p q : V d × Fin n}, (K.gr X ρ n).Reachable p q → (K.fin X ρ a₀ F).Reachable (p.1, .inl p.2) (q.1, .inl q.2) := by
    intro p q h
    exact h.map (⟨fun p : V d × Fin n => ((p.1, .inl p.2) : V d × Lay n), fun h => h⟩ : K.gr X ρ n →g K.fin X ρ a₀ F)
  have hup : ∀ u, u ∈ ends (ρ n) → (K.fin X ρ a₀ F).Adj (u, .inl l) (u, .inr a₀) := fun u hu => ⟨hl, rfl, rfl, hu⟩
  have hF : ∀ x y, F.Reachable x y → (K.fin X ρ a₀ F).Reachable (x.1, .inr x.2) (y.1, .inr y.2) := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      refine Reachable.trans ?_ ih
      by_cases h : x.2 = a₀ ∧ y.2 = a₀ ∧ (ρ n).Adj x.1 y.1
      · obtain ⟨h1, h2, h3⟩ := h
        rw [h1, h2]
        have h4 := hI.link l hl _ _ h3
        exact ((hup _ (mem_ends'.mpr ⟨_, h3⟩)).symm.reachable.trans (hold h4)).trans (hup _ (mem_ends'.mpr ⟨_, h3.symm⟩)).reachable
      · exact Adj.reachable (show (K.fin X ρ a₀ F).Adj (x.1, .inr x.2) (y.1, .inr y.2) from ⟨hxy, h⟩)
  have hall : ∀ p : V d × Lay n, ∃ x : V d × V 2, (K.fin X ρ a₀ F).Reachable p (x.1, .inr x.2) := by
    rintro ⟨v, a | s⟩
    · obtain ⟨q, h1, h2⟩ := hI.free (v, a) a.isLt
      obtain ⟨h3, h4⟩ := pend_last.mp h1
      have h5 : q.2 = l := Fin.ext (by omega)
      refine ⟨(q.1, a₀), (hold h2).trans ?_⟩
      rw [h5]
      exact (hup _ h4).reachable
    · exact ⟨(v, s), Reachable.refl _⟩
  obtain ⟨x, hx⟩ := hall p
  obtain ⟨y, hy⟩ := hall q
  exact (hx.trans (hF x y (hconn x y))).trans hy.symm

omit hL in
/-- The matching `ρ n` is not empty. -/
lemma last_ne (hn : 0 < n) (hI : K.Inv X ρ n) : ρ n ≠ ⊥ := by
  obtain ⟨q, h1, _⟩ := hI.free (fun _ => false, ⟨0, hn⟩) hn
  intro h
  have := (pend_last.mp h1).2
  rw [h, ends_bot] at this
  exact notMem_empty _ this

/-- The final graph is contained in the product of the cube with a graph on the layers. -/
lemma fin_le (T : SimpleGraph (Lay n)) (hF : F ≤ Q d □ Q 2) (hC : ∀ a b v, v ∈ K.C a b → T.Adj (.inl a) (.inl b))
    (hs : ∀ a b : Fin n, b.val = a.val + 1 → T.Adj (.inl a) (.inl b)) (hlast : ∀ a : Fin n, a.val + 1 = n → T.Adj (.inl a) (.inr a₀))
    (hsq : ∀ s t, (Q 2).Adj s t → T.Adj (.inr s) (.inr t)) : K.fin X ρ a₀ F ≤ Q d □ T := by
  rintro ⟨u, a | s⟩ ⟨w, b | t⟩ h
  · obtain ⟨h1, _, ⟨h2, h3, _⟩ | ⟨h2, h3⟩⟩ := h
    · exact Or.inl ⟨(hL.layer a h1).le h3, congrArg Sum.inl h2⟩
    · refine Or.inr ⟨?_, h2⟩
      rcases h3 with h3 | ⟨h3, _⟩ | ⟨h3, _⟩
      · exact hC a b u h3
      · exact hs a b h3
      · exact (hs b a h3).symm
  · obtain ⟨h1, rfl, h2, _⟩ := h
    exact Or.inr ⟨hlast a h1, h2⟩
  · obtain ⟨h1, rfl, h2, _⟩ := h
    exact Or.inr ⟨(hlast b h1).symm, h2.symm⟩
  · rcases hF h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, congrArg Sum.inr h2⟩
    · exact Or.inr ⟨hsq s t h1, h2⟩

end Good

/-! ### Decoding -/

lemma decode_X (hL : K.Loc X ρ n) (a : Fin n) (u w : V d) :
    (X a.val).Adj u w ↔ (K.fin X ρ a₀ F).Adj (u, .inl a) (w, .inl a) ∨ (ρ (a.val + 1)).Adj u w := by
  constructor
  · intro h
    by_cases h1 : (ρ (a.val + 1)).Adj u w
    · exact Or.inr h1
    · exact Or.inl ⟨a.isLt, a.isLt, Or.inl ⟨rfl, h, h1⟩⟩
  · rintro (⟨_, _, ⟨_, h, _⟩ | ⟨_, h⟩⟩ | h)
    · exact h
    · exact absurd rfl (K.vert_ne ρ h)
    · exact hL.le a a.isLt h

lemma decode_C (hL : K.Loc X ρ n) (a b : Fin n) (v : V d) :
    v ∈ K.C a b ↔ (K.fin X ρ a₀ F).Adj (v, .inl a) (v, .inl b) ∧
      ¬ ((b.val = a.val + 1 ∧ v ∈ ends (ρ b.val)) ∨ (a.val = b.val + 1 ∧ v ∈ ends (ρ a.val))) := by
  constructor
  · intro h
    refine ⟨⟨a.isLt, b.isLt, Or.inr ⟨rfl, Or.inl h⟩⟩, ?_⟩
    have hB := K.mem_all h
    rintro (⟨_, h1⟩ | ⟨_, h1⟩)
    · exact Finset.disjoint_left.mp (hL.disj _ b.isLt.le) h1 hB
    · exact Finset.disjoint_left.mp (hL.disj _ a.isLt.le) h1 hB
  · rintro ⟨⟨_, _, ⟨_, h, _⟩ | ⟨_, h⟩⟩, h1⟩
    · exact absurd rfl h.ne
    · exact h.resolve_right h1

lemma decode_F (hFR : ∀ u w, (ρ n).Adj u w → F.Adj (u, a₀) (w, a₀)) (u w : V d) (s t : V 2) :
    F.Adj (u, s) (w, t) ↔ (K.fin X ρ a₀ F).Adj (u, .inr s) (w, .inr t) ∨ (s = a₀ ∧ t = a₀ ∧ (ρ n).Adj u w) := by
  constructor
  · intro h
    by_cases h1 : s = a₀ ∧ t = a₀ ∧ (ρ n).Adj u w
    · exact Or.inr h1
    · exact Or.inl ⟨h, h1⟩
  · rintro (h | ⟨rfl, rfl, h⟩)
    · exact h.1
    · exact hFR u w h

end Cont

end GrayFine.Glue
