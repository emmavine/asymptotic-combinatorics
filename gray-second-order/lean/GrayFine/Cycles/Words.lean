module

public import GrayFine.Cycles.Walsh

/-!
# Cycles as closed words

`X` is a set of horizontal edges and `P` a partial matching (the jumps). A cycle of `X ⊔ P` is read as a word: a list of
steps, each with its type (`true` in `X`, `false` in `P`) and its end. The horizontal edges of the cycle can be
recovered from the word.
-/

@[expose] public section

open SimpleGraph Finset
open RuskeySavage (V)
open RuskeySavage renaming flip → bitFlip
open scoped Classical

noncomputable section

namespace GrayFine.Cycles

section General
variable {α : Type} [Fintype α] {X X' P : SimpleGraph α} {u v w : α}

/-- The graph of a step. -/
def stepG (X P : SimpleGraph α) (b : Bool) : SimpleGraph α := if b then X else P

/-- `L` is a word from `u` to `v`. -/
def Word (X P : SimpleGraph α) : α → List (Bool × α) → α → Prop
  | u, [], v => u = v
  | u, a :: L, v => (stepG X P a.1).Adj u a.2 ∧ Word X P a.2 L v

/-- The pattern of a word. -/
def pat (L : List (Bool × α)) : List Bool := L.map Prod.fst

omit [Fintype α] in
lemma Word.mono (h : X ≤ X') : ∀ {L : List (Bool × α)} {u : α}, Word X P u L v → Word X' P u L v
  | [], _, hw => hw
  | (true, _) :: _, _, hw => ⟨h hw.1, hw.2.mono h⟩
  | (false, _) :: _, _, hw => ⟨hw.1, hw.2.mono h⟩

/-- The words with a given pattern. -/
def wordsOf (X P : SimpleGraph α) : List Bool → α → α → Finset (List (Bool × α))
  | [], u, v => if u = v then {[]} else ∅
  | b :: s, u, v => (univ.filter fun w => (stepG X P b).Adj u w).biUnion fun w =>
      (wordsOf X P s w v).image fun L => (b, w) :: L

lemma mem_wordsOf {L : List (Bool × α)} {u v : α} : Word X P u L v → L ∈ wordsOf X P (pat L) u v := by
  induction L generalizing u with
  | nil => intro h; simp [wordsOf, pat, show u = v from h]
  | cons a L ih =>
    intro h
    rw [pat, List.map_cons, wordsOf, mem_biUnion]
    exact ⟨a.2, mem_filter.mpr ⟨mem_univ _, h.1⟩, mem_image.mpr ⟨L, ih h.2, rfl⟩⟩

lemma cons_mem_wordsOf {b : Bool} {s : List Bool} {L : List (Bool × α)} (h : (stepG X P b).Adj u w)
    (hL : L ∈ wordsOf X P s w v) : (b, w) :: L ∈ wordsOf X P (b :: s) u v :=
  mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, h⟩, mem_image.mpr ⟨L, hL, rfl⟩⟩

lemma wordsOf_card_cons (b : Bool) (s : List Bool) (u v : α) :
    (wordsOf X P (b :: s) u v).card ≤ ∑ w, if (stepG X P b).Adj u w then (wordsOf X P s w v).card else 0 := by
  rw [wordsOf, ← sum_filter]
  exact card_biUnion_le.trans (sum_le_sum fun w _ => card_image_le)

/-- The horizontal edges of a word. -/
def trueEdges : α → List (Bool × α) → List (Sym2 α)
  | _, [] => []
  | u, (b, w) :: L => if b then s(u, w) :: trueEdges w L else trueEdges w L

/-- The graph of the horizontal edges of a word. -/
def decode (u : α) (L : List (Bool × α)) : SimpleGraph α := fromEdgeSet {e | e ∈ trueEdges u L}

omit [Fintype α] in
lemma trueEdges_length : ∀ (L : List (Bool × α)) (u : α), (trueEdges u L).length = (pat L).count true
  | [], _ => rfl
  | (true, w) :: L, u => by simp [trueEdges, pat, trueEdges_length L w]
  | (false, w) :: L, u => by simp [trueEdges, pat, trueEdges_length L w]

/-- The word of a walk. -/
def ofWalk : {u v : α} → (X ⊔ P).Walk u v → List (Bool × α)
  | _, _, .nil => []
  | u, _, .cons (v := w) _ q => (decide (X.Adj u w), w) :: ofWalk q

omit [Fintype α] in
lemma ofWalk_word : ∀ {u v : α} (p : (X ⊔ P).Walk u v), Word X P u (ofWalk p) v
  | _, _, .nil => rfl
  | u, _, .cons (v := w) h q => by
    refine ⟨?_, ofWalk_word q⟩
    by_cases hx : X.Adj u w
    · simp [stepG, hx]
    · simpa [stepG, hx] using h

omit [Fintype α] in
lemma ofWalk_length : ∀ {u v : α} (p : (X ⊔ P).Walk u v), (ofWalk p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ q => by simp [ofWalk, ofWalk_length q]

omit [Fintype α] in
lemma ofWalk_edges : ∀ {u v : α} (p : (X ⊔ P).Walk u v),
    trueEdges u (ofWalk p) = p.edges.filter fun e => decide (e ∈ X.edgeSet)
  | _, _, .nil => rfl
  | u, _, .cons (v := w) h q => by
    by_cases hx : X.Adj u w <;> simp [ofWalk, trueEdges, hx, ofWalk_edges q, List.filter_cons]

/-! ### Closed components -/

omit [Fintype α] in
lemma supp_adj {Y : SimpleGraph α} {c : Y.ConnectedComponent} {a b : α} (h : Y.Adj a b) : a ∈ c.supp ↔ b ∈ c.supp := by
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff, ConnectedComponent.connectedComponentMk_eq_of_adj h]

/-- The part of a graph inside a set. -/
def inside (G : SimpleGraph α) (s : Set α) : SimpleGraph α where
  Adj a b := G.Adj a b ∧ a ∈ s ∧ b ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A cycle is traversed by a closed walk, which starts with a given edge. -/
lemma exists_walk {Y : SimpleGraph α} {c : Y.ConnectedComponent} (hc : Closed Y c) (hu : u ∈ c.supp) (hw : Y.Adj u w) :
    ∃ p : Y.Walk u u, p.IsCycle ∧ p.snd = w ∧ (∀ x, x ∈ p.support ↔ x ∈ c.supp) ∧
      ∀ a b, Y.Adj a b → a ∈ c.supp → s(a, b) ∈ p.edges := by
  let Z := inside Y c.supp
  have hZ : Z ≤ Y := fun _ _ h => h.1
  have hn (v : α) (hv : v ∈ c.supp) : Z.neighborSet v = Y.neighborSet v := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, hv, (supp_adj h).mp hv⟩⟩
  have hcyc : Z.IsCycles := by
    rintro v ⟨x, hx⟩
    rw [hn v hx.2.1]
    exact hc v hx.2.1
  have hs : (Z.connectedComponentMk u).supp = c.supp := by
    ext x
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    constructor
    · intro h
      have := (h.mono hZ)
      rw [ConnectedComponent.mem_supp_iff] at hu ⊢
      rw [← hu]
      exact ConnectedComponent.sound this
    · intro hx
      have h : Y.Reachable x u := by
        rw [ConnectedComponent.mem_supp_iff] at hu hx
        exact ConnectedComponent.exact (hx.trans hu.symm)
      obtain ⟨q⟩ := h
      clear hn hcyc
      induction q with
      | nil => exact Reachable.refl _
      | cons ha q ih =>
        have hy := (supp_adj ha).mp hx
        exact (Adj.reachable (show Z.Adj _ _ from ⟨ha, hx, hy⟩)).trans (ih hu hw hy)
  have hzw : Z.Adj u w := ⟨hw, hu, (supp_adj hw).mp hu⟩
  obtain ⟨p, hp, hv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := Z.connectedComponentMk u) rfl ⟨w, hzw⟩
  rw [hs] at hv
  have hall (a : α) (ha : a ∈ c.supp) : p.toSubgraph.neighborSet a = Z.neighborSet a := by
    refine Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset a) ?_ (Set.toFinite _)
    rw [hp.ncard_neighborSet_toSubgraph_eq_two ((p.mem_verts_toSubgraph).mp (hv ▸ ha)), hn a ha]
    exact (hc a ha).le
  have h0 : p.toSubgraph.Adj u w := by
    have : w ∈ p.toSubgraph.neighborSet u := by rw [hall u hu]; exact hzw
    exact this
  obtain ⟨p', hp', hs', hv'⟩ := hp.exists_isCycle_snd_verts_eq h0
  rw [hv] at hv'
  have hall' (a : α) (ha : a ∈ c.supp) : p'.toSubgraph.neighborSet a = Z.neighborSet a := by
    refine Set.eq_of_subset_of_ncard_le (p'.toSubgraph.neighborSet_subset a) ?_ (Set.toFinite _)
    rw [hp'.ncard_neighborSet_toSubgraph_eq_two ((p'.mem_verts_toSubgraph).mp (hv' ▸ ha)), hn a ha]
    exact (hc a ha).le
  refine ⟨p'.mapLe hZ, hp'.mapLe hZ, ?_, fun x => ?_, fun a b hab ha => ?_⟩
  · simpa using hs'
  · rw [← hv', Walk.mem_verts_toSubgraph]
    simp
  · have : b ∈ p'.toSubgraph.neighborSet a := by
      rw [hall' a ha]
      exact ⟨hab, ha, (supp_adj hab).mp ha⟩
    have := (Walk.mem_edges_toSubgraph p').mp (Subgraph.mem_edgeSet.mpr this)
    simpa using this

/-- **Every cycle is a closed word**, which starts with a given edge. -/
theorem exists_word (hd : ∀ a b, X.Adj a b → ¬ P.Adj a b) {c : (X ⊔ P).ConnectedComponent} (hc : Closed (X ⊔ P) c)
    (hu : u ∈ c.supp) (hw : (X ⊔ P).Adj u w) :
    ∃ L, Word X P u ((decide (X.Adj u w), w) :: L) u ∧ decode u ((decide (X.Adj u w), w) :: L) = inside X c.supp ∧
      (pat ((decide (X.Adj u w), w) :: L)).count true = (inside X c.supp).edgeSet.ncard ∧
      (pat ((decide (X.Adj u w), w) :: L)).length = c.supp.ncard := by
  obtain ⟨p, hp, hs, hv, he⟩ := exists_walk hc hu hw
  cases p with
  | nil => exact (hp.not_nil Walk.nil_nil).elim
  | @cons _ y _ h q =>
    have hy : y = w := by simpa using hs
    subst hy
    have hset : ∀ e, e ∈ trueEdges u (ofWalk (Walk.cons h q)) ↔ e ∈ (inside X c.supp).edgeSet := by
      intro e
      rw [ofWalk_edges, List.mem_filter, decide_eq_true_iff]
      induction e with | _ a b
      rw [mem_edgeSet, mem_edgeSet]
      constructor
      · rintro ⟨h1, h2⟩
        have ha := (hv a).mp (Walk.fst_mem_support_of_mem_edges _ h1)
        exact ⟨h2, ha, (supp_adj (Or.inl h2)).mp ha⟩
      · rintro ⟨h1, h2, -⟩
        exact ⟨he a b (Or.inl h1) h2, h1⟩
    refine ⟨ofWalk q, ofWalk_word (Walk.cons h q), ?_, ?_, ?_⟩
    · change decode u (ofWalk (Walk.cons h q)) = _
      rw [decode, show {e | e ∈ trueEdges u (ofWalk (Walk.cons h q))} = (inside X c.supp).edgeSet from Set.ext hset,
        fromEdgeSet_edgeSet]
    · change (pat (ofWalk (Walk.cons h q))).count true = _
      rw [← trueEdges_length _ u, ← List.toFinset_card_of_nodup, ← Set.ncard_coe_finset]
      · congr 1
        ext e
        rw [List.coe_toFinset]
        exact hset e
      · rw [ofWalk_edges]
        exact hp.isCircuit.isTrail.edges_nodup.filter _
    · change (pat (ofWalk (Walk.cons h q))).length = _
      rw [pat, List.length_map, ofWalk_length, Walk.length_cons, ← Walk.length_support, ← List.toFinset_card_of_nodup,
        ← Set.ncard_coe_finset]
      · congr 1
        ext x
        rw [List.coe_toFinset, Set.mem_ofPred_eq, ← hv x, Walk.support_cons, List.mem_cons]
        refine ⟨Or.inr, ?_⟩
        rintro (rfl | h')
        · exact q.end_mem_support
        · exact h'
      · exact hp.support_nodup

end General

/-! ### Counting words -/

variable {d : ℕ}

lemma wordsOf_card (P : SimpleGraph (V d)) (s : List Bool) (u v : V d) :
    ((wordsOf (Q d) P s u v).card : ℝ) ≤ patt P s u v := by
  induction s generalizing u with
  | nil =>
    simp only [wordsOf, patt, List.map_nil, List.prod_nil, Matrix.one_apply]
    split <;> simp
  | cons b s ih =>
    rw [patt_cons]
    change _ ≤ ∑ w, (if b then mat (Q d) else mat P) u w * patt P s w v
    refine (Nat.cast_le.mpr (wordsOf_card_cons b s u v)).trans ?_
    push_cast
    refine sum_le_sum fun w _ => ?_
    have h : (if b then mat (Q d) else mat P) u w = if (stepG (Q d) P b).Adj u w then 1 else 0 := by
      cases b <;> rfl
    rw [h]
    split
    · rw [one_mul]; exact ih w
    · rw [zero_mul]

end GrayFine.Cycles
