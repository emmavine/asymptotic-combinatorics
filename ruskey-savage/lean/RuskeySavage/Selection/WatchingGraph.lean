module

public import Mathlib

@[expose] public section

/-!
# The watching lemma: only one hole has to be watched (graph part)

At the first successful test, the component of the fixed hole `h` (or of the fixed chord) is a path `p` with
ends `s₁`, `s₂`, the two contacts proposed for the hole `g`. By point (ii) of the reading proposition, every completion
of the same past gives `g` one of these two contacts or both, and no other edge. Then, in any graph of degree at
most two containing `p` and such a choice at `g`, **every cycle that meets `p` passes through `g`** and stays in
`p` plus `g`. Hence a later successful test, which closes such a cycle through a hole `g'` outside `p`, has
`g' = g` (`watch_unique`). The other letter at the same position and tests made before the contacts of `g` are
visible need no separate case.
-/

namespace Combined.Draw

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- In a graph of degree at most two, a cycle contains all the neighbours of its vertices. -/
lemma cycle_closed (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) {u x y : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hx : x ∈ c.support) (hxy : G.Adj x y) :
    y ∈ c.support ∧ (G.neighborSet x).ncard = 2 := by
  have two := hc.ncard_neighborSet_toSubgraph_eq_two hx
  have sub : c.toSubgraph.neighborSet x ⊆ G.neighborSet x := c.toSubgraph.neighborSet_subset x
  have eq : c.toSubgraph.neighborSet x = G.neighborSet x :=
    Set.eq_of_subset_of_ncard_le sub (by rw [two]; exact hdeg x) (Set.toFinite _)
  refine ⟨?_, by rw [← eq]; exact two⟩
  have : y ∈ c.toSubgraph.neighborSet x := by rw [eq]; exact hxy
  exact c.mem_verts_toSubgraph.1 (c.toSubgraph.edge_vert this.symm)

/-- A set closed under adjacency is closed under walks. -/
lemma walk_stays {S : V → Prop} (h : ∀ x y, S x → G.Adj x y → S y) {a b : V} (w : G.Walk a b) (ha : S a) :
    ∀ z ∈ w.support, S z := by
  induction w with
  | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
  | cons e w ih =>
    intro z hz
    rcases List.mem_cons.1 (Walk.support_cons e w ▸ hz) with k | k
    · rwa [k]
    · exact ih (h _ _ ha e) z k

/-- Along a path with distinct ends, the neighbours of an inner vertex, or of an end together with an outer
neighbour, are all the neighbours. -/
lemma path_neighbours (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) {s₁ s₂ g x y : V} {p : G.Walk s₁ s₂}
    (hp : p.IsPath) (hne : s₁ ≠ s₂) (hg : g ∉ p.support) (h₁ : G.Adj s₁ g) (h₂ : G.Adj s₂ g)
    (hx : x ∈ p.support) (hxy : G.Adj x y) : y = g ∨ y ∈ p.support := by
  have nn : ¬ p.Nil := fun k => hne k.eq
  have inP : ∀ z, p.toSubgraph.Adj x z → z ∈ p.support := fun z hz =>
    p.mem_verts_toSubgraph.1 (p.toSubgraph.edge_vert hz.symm)
  -- two distinct known neighbours exhaust the neighbours
  have full : ∀ a b : V, a ≠ b → G.Adj x a → G.Adj x b → y = a ∨ y = b := by
    intro a b hab ha hb
    have sub : ({a, b} : Set V) ⊆ G.neighborSet x := by
      rintro z (rfl | rfl)
      exacts [ha, hb]
    have eq : ({a, b} : Set V) = G.neighborSet x :=
      Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_pair hab]; exact hdeg x) (Set.toFinite _)
    have : y ∈ ({a, b} : Set V) := by rw [eq]; exact hxy
    simpa using this
  obtain ⟨i, hi, il⟩ := Walk.mem_support_iff_exists_getVert.1 hx
  rcases eq_or_ne i 0 with i0 | i0
  · have xs : x = s₁ := by rw [← hi, i0, Walk.getVert_zero]
    have a : p.toSubgraph.Adj x p.snd := by
      rw [xs]
      have : p.snd ∈ p.toSubgraph.neighborSet s₁ := by
        rw [hp.neighborSet_toSubgraph_startpoint nn]; rfl
      exact this
    have ne : p.snd ≠ g := fun k => hg (k ▸ inP _ a)
    rcases full _ _ ne (p.toSubgraph.adj_sub a) (xs ▸ h₁) with k | k
    · exact Or.inr (k ▸ inP _ a)
    · exact Or.inl k
  rcases eq_or_lt_of_le il with il' | il'
  · have xs : x = s₂ := by rw [← hi, il', Walk.getVert_length]
    have a : p.toSubgraph.Adj x p.penultimate := by
      rw [xs]
      have : p.penultimate ∈ p.toSubgraph.neighborSet s₂ := by
        rw [hp.neighborSet_toSubgraph_endpoint nn]; rfl
      exact this
    have ne : p.penultimate ≠ g := fun k => hg (k ▸ inP _ a)
    rcases full _ _ ne (p.toSubgraph.adj_sub a) (xs ▸ h₂) with k | k
    · exact Or.inr (k ▸ inP _ a)
    · exact Or.inl k
  · have two := hp.ncard_neighborSet_toSubgraph_internal_eq_two i0 il'
    rw [hi] at two
    obtain ⟨a, b, hab, e⟩ := Set.ncard_eq_two.1 two
    have ha : p.toSubgraph.Adj x a := by
      change a ∈ p.toSubgraph.neighborSet x
      rw [e]; exact Set.mem_insert _ _
    have hb : p.toSubgraph.Adj x b := by
      change b ∈ p.toSubgraph.neighborSet x
      rw [e]; exact Set.mem_insert_of_mem _ rfl
    rcases full a b hab (p.toSubgraph.adj_sub ha) (p.toSubgraph.adj_sub hb) with k | k
    · exact Or.inr (k ▸ inP _ ha)
    · exact Or.inr (k ▸ inP _ hb)

/-- **The watching lemma.** `p` is a path from `s₁` to `s₂` avoiding `g`; `g` has at least one of the edges
towards `s₁`, `s₂` and no other edge. Then every cycle that meets `p` passes through `g` and is contained in
`p` plus `g`. -/
theorem cycle_through_watched (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) {s₁ s₂ g : V} {p : G.Walk s₁ s₂}
    (hp : p.IsPath) (hne : s₁ ≠ s₂) (hg : g ∉ p.support) (some : G.Adj g s₁ ∨ G.Adj g s₂)
    (only : ∀ y, G.Adj g y → y = s₁ ∨ y = s₂) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (meet : ∃ x ∈ p.support, x ∈ c.support) :
    g ∈ c.support ∧ ∀ z ∈ c.support, z = g ∨ z ∈ p.support := by
  classical
  obtain ⟨x, xp, xc⟩ := meet
  have closed : ∀ a b, a ∈ c.support → G.Adj a b → b ∈ c.support := fun a b ha hab =>
    (cycle_closed hdeg hc ha hab).1
  -- every vertex of the path lies on the cycle
  have all : ∀ z ∈ p.support, z ∈ c.support := by
    have s1 : s₁ ∈ c.support :=
      walk_stays closed (p.takeUntil x xp).reverse xc _ (by simp)
    exact walk_stays closed p s1
  have gc : g ∈ c.support := by
    rcases some with h | h
    · exact closed _ _ (all _ p.start_mem_support) h.symm
    · exact closed _ _ (all _ p.end_mem_support) h.symm
  -- hence `g` has degree two
  have both : G.Adj g s₁ ∧ G.Adj g s₂ := by
    have two : (G.neighborSet g).ncard = 2 := by
      obtain ⟨y, hy⟩ : ∃ y, G.Adj g y := by
        rcases some with h | h
        exacts [⟨_, h⟩, ⟨_, h⟩]
      exact (cycle_closed hdeg hc gc hy).2
    have sub : G.neighborSet g ⊆ {s₁, s₂} := fun y hy => only y hy
    have eq : G.neighborSet g = {s₁, s₂} :=
      Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_pair hne, two]) (Set.toFinite _)
    constructor
    · change s₁ ∈ G.neighborSet g
      rw [eq]; exact Set.mem_insert _ _
    · change s₂ ∈ G.neighborSet g
      rw [eq]; exact Set.mem_insert_of_mem _ rfl
  refine ⟨gc, fun z hz => ?_⟩
  -- `p` plus `g` is closed under adjacency
  have U : ∀ a b, (a = g ∨ a ∈ p.support) → G.Adj a b → (b = g ∨ b ∈ p.support) := by
    intro a b ha hab
    rcases ha with rfl | ha
    · rcases only b hab with k | k
      · exact Or.inr (k ▸ p.start_mem_support)
      · exact Or.inr (k ▸ p.end_mem_support)
    · exact path_neighbours hdeg hp hne hg both.1.symm both.2.symm ha hab
  have uc : u ∈ c.support := c.start_mem_support
  have xU : u = g ∨ u ∈ p.support :=
    walk_stays (S := fun a => a = g ∨ a ∈ p.support) U (c.takeUntil x xc).reverse (Or.inr xp) u (by simp)
  exact walk_stays (S := fun a => a = g ∨ a ∈ p.support) U c xU z hz

/-- A successful later test closes a cycle that meets `p` through a hole `g'` outside `p`: then `g' = g`. -/
theorem watch_unique (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) {s₁ s₂ g g' : V} {p : G.Walk s₁ s₂}
    (hp : p.IsPath) (hne : s₁ ≠ s₂) (hg : g ∉ p.support) (some : G.Adj g s₁ ∨ G.Adj g s₂)
    (only : ∀ y, G.Adj g y → y = s₁ ∨ y = s₂) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (meet : ∃ x ∈ p.support, x ∈ c.support) (hg' : g' ∈ c.support) (out : g' ∉ p.support) : g' = g :=
  ((cycle_through_watched hdeg hp hne hg some only hc meet).2 g' hg').resolve_right out

end Combined.Draw
