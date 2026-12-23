module

public import RuskeySavage.Basic.Regions

@[expose] public section

/-!
# Components, chords, marks, places and pieces

All the components are read with `Reach F u v` (same component of the graph of edges `F`,
`Foundations/Definitions.lean`). The sets of edges considered have degrees at most two: a component with a vertex
of degree one is therefore a path, and its ends are its vertices of degree one.

*Places.* A forest `P` with degrees at most two carries `2 - deg_P v` places at `v`. They are named
`(v, false)` and `(v, true)`; the second one exists only if `v` is isolated. A *piece* is a pair of places
of the same component (`SamePiece`). Everything is thus a function of `P`: there is no further datum.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined

open Finset SimpleGraph RuskeySavage

section Generic

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The edge `g` is in the component of `u` for `F`. -/
def InComp (F : Finset (Sym2 α)) (u : α) (g : Sym2 α) : Prop := ∃ v ∈ g, Reach F u v

/-- Every cycle of the graph `F` goes through an element of `T`. -/
def CyclesHit (F : Finset (Sym2 α)) (T : Finset α) : Prop :=
  ∀ (u : α) (p : (edgeGraph F).Walk u u), p.IsCycle → ∃ t ∈ T, t ∈ p.support

/-- `u ≠ v` are the two ends of a path component of `F` (with at least one edge). -/
def PathEnds (F : Finset (Sym2 α)) (u v : α) : Prop :=
  u ≠ v ∧ deg F u = 1 ∧ deg F v = 1 ∧ Reach F u v

/-- The component of `u` is a cycle (all its vertices have degree two). -/
def IsCycleComp (F : Finset (Sym2 α)) (u : α) : Prop := ∀ w, Reach F u w → deg F w = 2

open Classical in
/-- A component of a graph with degrees at most two has at most two "demands" `2 - deg`. In particular it
has at most two vertices of degree one. -/
theorem comp_rr_le {F : Finset (Sym2 α)} (hl : IsLoopless F) (h2 : ∀ v, deg F v ≤ 2) (x : α) :
    ∑ y ∈ univ.filter (fun y => Reach F x y), ForestPieces.rr F y ≤ 2 := by
  set K := univ.filter (fun y => Reach F x y) with hK
  set EK := F.filter (fun e => ∀ y ∈ e, Reach F x y) with hEK
  have hdegK : ∀ y ∈ K, deg F y = deg EK y := by
    intro y hy
    have hy' : Reach F x y := (mem_filter.1 hy).2
    symm
    exact deg_filter_eq _ _ _ fun e he hye z hz => hy'.trans' (reach_of_mem hl he hye hz)
  have hdeg0 : ∀ y ∉ K, deg EK y = 0 := by
    intro y hy
    rw [deg_eq_zero_iff]
    intro e he hye
    exact hy (mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2 y hye⟩)
  have hsum : ∑ y ∈ K, deg F y = 2 * EK.card := by
    rw [← ForestPieces.sum_deg_eq (hl.mono (filter_subset _ _)), ← sum_subset (subset_univ K)]
    · exact sum_congr rfl hdegK
    · intro y _ hy; exact hdeg0 y hy
  have hcb : K.card ≤ EK.card + 1 := ForestPieces.conn_bound F x
  have h3 : ∑ y ∈ K, (ForestPieces.rr F y + deg F y) = 2 * K.card := by
    rw [card_eq_sum_ones, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold ForestPieces.rr; have := h2 y; omega
  rw [sum_add_distrib, hsum] at h3
  omega

end Generic

section Cube

variable {n : ℕ}

open Classical in
/-- The chords: free edges that join the two ends of a path component of `M ∪ G` that has at least one edge
of `G` and contains no element of `T`. This is the set `J` of (T6). With `T = ∅` these are the "terminal
chords". -/
noncomputable def chords (M G : Finset (Sym2 (V n))) (T : Finset (V n)) : Finset (Sym2 (V n)) :=
  (freeE M).filter fun e => ∃ u v, e = s(u, v) ∧ PathEnds (M ∪ G) u v ∧
    (∃ g ∈ G, InComp (M ∪ G) u g) ∧ ∀ t ∈ T, ¬ Reach (M ∪ G) u t

open Classical in
/-- Marked positions (ch. 13): neither `v` nor its prescribed partner touches an edge of `F`. -/
noncomputable def marked (M F : Finset (Sym2 (V n))) : Finset (V n) :=
  univ.filter fun v => deg F v = 0 ∧ ∀ w, s(v, w) ∈ M → deg F w = 0

/-- The four positions of a couple of verticals of neighbouring indices `{v, v^s}`, `{v^i, v^{is}}`. -/
def couplePos (s : Fin n) (c : V n × Fin n) : Finset (V n) :=
  {c.1, fl s c.1, fl c.2 c.1, fl s (fl c.2 c.1)}

/-- A place: a position and a copy number. -/
abbrev Place (n : ℕ) := V n × Bool

/-- The place exists: two places at an isolated vertex of `P`, one at an end of a path. -/
def Active (P : Finset (Sym2 (V n))) (p : Place n) : Prop :=
  if p.2 then deg P p.1 = 0 else deg P p.1 ≤ 1

instance (P : Finset (Sym2 (V n))) (p : Place n) : Decidable (Active P p) := by
  unfold Active; infer_instance

/-- The two places of the same piece. -/
def SamePiece (P : Finset (Sym2 (V n))) (p q : Place n) : Prop :=
  Active P p ∧ Active P q ∧ p ≠ q ∧ Reach P p.1 q.1

/-- Type of a place: (region, parity), `true` = even. -/
def ptype (o : Option (Fin n)) (p : Place n) : Bool × Bool :=
  (regBit o p.1, decide (IsEvenV p.1))

/-! ## Checks -/

/-- Check: there are `2 - deg_P v` places at `v`. -/
theorem card_active {P : Finset (Sym2 (V n))} {v : V n} (h : deg P v ≤ 2) :
    (univ.filter fun c : Bool => Active P (v, c)).card = 2 - deg P v := by
  have : univ.filter (fun c : Bool => Active P (v, c)) =
      if deg P v = 0 then univ else if deg P v = 1 then {false} else ∅ := by
    ext c
    split_ifs with h0 h1 <;> cases c <;> simp [Active] <;> omega
  rw [this]
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · simp; omega

lemma Active.deg_le_one {P : Finset (Sym2 (V n))} {p : Place n} (h : Active P p) :
    deg P p.1 ≤ 1 := by
  unfold Active at h
  split_ifs at h with hp
  · omega
  · exact h

/-- Check: in a forest of paths, every place has exactly one twin place. -/
theorem existsUnique_mate {P : Finset (Sym2 (V n))} (hP : IsLinearForest P) {p : Place n}
    (hp : Active P p) : ∃! q, SamePiece P p q := by
  obtain ⟨other, ho⟩ := ForestPieces.exists_pieceStr hP
  obtain ⟨v, c⟩ := p
  have hv1 : deg P v ≤ 1 := hp.deg_le_one
  have hrr : 0 < ForestPieces.rr P v := by unfold ForestPieces.rr; omega
  rcases Nat.lt_or_ge 0 (deg P v) with h1 | h0
  · -- an end of a path
    have hd : deg P v = 1 := by omega
    have hc : c = false := by
      cases c with
      | false => rfl
      | true => simp [Active, hd] at hp
    subst hc
    have hne : other v ≠ v := fun h => by
      have := (ho.fixed_iff v hrr).1 h; unfold ForestPieces.rr at this; omega
    have hw := ho.end_other v hrr
    have hw1 : deg P (other v) = 1 := by
      have h2 : ForestPieces.rr P (other v) ≠ 2 := fun h => by
        have := (ho.fixed_iff _ hw).2 h
        rw [ho.invol v hrr] at this; exact hne this.symm
      unfold ForestPieces.rr at hw h2; omega
    refine ⟨(other v, false), ⟨hp, by simp [Active, hw1], fun h => hne (congrArg Prod.fst h).symm,
      ho.reach v hrr⟩, ?_⟩
    rintro ⟨u, d⟩ ⟨-, hu, hvu, hr⟩
    have hu1 := hu.deg_le_one
    have hru : 0 < ForestPieces.rr P u := by unfold ForestPieces.rr; simp only at hu1; omega
    rcases ho.uniq v u hrr hru hr with h | h
    · subst h
      cases d with
      | false => exact absurd rfl hvu
      | true => simp [Active, hd] at hu
    · have : u = other v := by rw [h, ho.invol u hru]
      subst this
      cases d with
      | false => rfl
      | true => simp [Active, hw1] at hu
  · -- an isolated vertex
    have hd : deg P v = 0 := by omega
    refine ⟨(v, !c), ⟨hp, by cases c <;> simp [Active, hd], by simp, Reachable.refl _⟩, ?_⟩
    rintro ⟨u, d⟩ ⟨-, -, hvu, hr⟩
    have : u = v := (ForestPieces.reach_isolated hd hr).symm
    subst this
    cases c <;> cases d <;> simp_all

lemma SamePiece.symm {P : Finset (Sym2 (V n))} {p q : Place n} (h : SamePiece P p q) :
    SamePiece P q p := ⟨h.2.1, h.1, h.2.2.1.symm, Reach.symm' h.2.2.2⟩

lemma mem_chords {M G : Finset (Sym2 (V n))} {T : Finset (V n)} {e : Sym2 (V n)} :
    e ∈ chords M G T ↔ e ∈ freeE M ∧ ∃ u v, e = s(u, v) ∧ PathEnds (M ∪ G) u v ∧
      (∃ g ∈ G, InComp (M ∪ G) u g) ∧ ∀ t ∈ T, ¬ Reach (M ∪ G) u t := by
  classical
  unfold chords; rw [mem_filter]

/-- Check: the chords form a matching (a vertex is the end of at most one path). -/
theorem chords_matching {M G : Finset (Sym2 (V n))} {T : Finset (V n)}
    (hF : ∀ v, deg (M ∪ G) v ≤ 2) (hloop : IsLoopless (M ∪ G)) (v : V n) :
    deg (chords M G T) v ≤ 1 := by
  classical
  refine card_le_one.2 fun e he e' he' => ?_
  obtain ⟨he, hv⟩ := mem_filter.1 he
  obtain ⟨he', hv'⟩ := mem_filter.1 he'
  -- two distinct ends `a, b` for `v` in the same component: three vertices of degree one
  have key : ∀ e ∈ chords M G T, v ∈ e → ∃ w, e = s(v, w) ∧ PathEnds (M ∪ G) v w := by
    intro e he hv
    obtain ⟨-, a, b, rfl, hab, -⟩ := mem_chords.1 he
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact ⟨b, rfl, hab⟩
    · exact ⟨a, Sym2.eq_swap, hab.1.symm, hab.2.2.1, hab.2.1, Reach.symm' hab.2.2.2⟩
  obtain ⟨a, rfl, ha⟩ := key e he hv
  obtain ⟨b, rfl, hb⟩ := key e' he' hv'
  by_contra hne
  have hab : a ≠ b := fun h => hne (by rw [h])
  have hsum := comp_rr_le hloop hF v
  have hsub : ({v, a, b} : Finset (V n)) ⊆ univ.filter (fun y => Reach (M ∪ G) v y) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hy with rfl | rfl | rfl
    exacts [Reachable.refl _, ha.2.2.2, hb.2.2.2]
  have h3 := (sum_le_sum_of_subset (f := ForestPieces.rr (M ∪ G)) hsub).trans hsum
  rw [sum_insert (by simp [ha.1, hb.1]), sum_pair hab] at h3
  have := ha.2.1; have := ha.2.2.1; have := hb.2.2.1
  unfold ForestPieces.rr at h3
  omega

end Cube

end Combined
