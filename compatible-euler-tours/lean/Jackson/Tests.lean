module

public import Jackson.Statement

/-!
# Tests of the definitions

Nothing in the proof of the theorems uses this file. It shows on small cases, and by a few general facts, that the definitions
of `Statement.lean` mean what they should, and that the hypotheses of the theorems can be satisfied.
-/

@[expose] public section

namespace CompatibleTours.Tests
open Ends Finset

/-! ## Small graphs -/

/-- One vertex with two loops (degree 4). -/
def bouquet : Ends Unit (Fin 2) := ⟨fun _ => (), fun _ => ()⟩

theorem bouquet_degree : bouquet.degree () = 4 := by decide

theorem id2_bijective : Function.Bijective (![0, 1] : Fin 2 → Fin 2) := by
  rw [← Finite.injective_iff_bijective]; decide

/-- The two loops, both in their reference direction. -/
def bouquetTour₁ : bouquet.Tour := ⟨(![0, 1] : Fin 2 → Fin 2), (![true, true] : Fin 2 → Bool), id2_bijective, fun _ => rfl⟩

/-- The same with the second loop reversed. -/
def bouquetTour₂ : bouquet.Tour := ⟨(![0, 1] : Fin 2 → Fin 2), (![true, false] : Fin 2 → Bool), id2_bijective, fun _ => rfl⟩

/-- The two tours are compatible: reversing a loop changes the transitions. -/
theorem bouquet_compatible : bouquetTour₁.Compatible bouquetTour₂ := by
  rw [Tour.Compatible, Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, h⟩
  revert i j; decide

/-- The triangle. -/
def triangle : Ends (Fin 3) (Fin 3) := ⟨id, fun i => i + 1⟩

theorem triangle_degree : ∀ v, triangle.degree v = 2 := by decide

/-- A tour of the triangle. -/
def triangleTour : triangle.Tour := ⟨fun i => i, fun _ => true, Function.bijective_id, fun _ => rfl⟩

/-- A directed tour of the triangle. -/
def triangleDiTour : triangle.DiTour := ⟨fun i => i, Function.bijective_id, fun _ => rfl⟩

/-- Two vertices, each with a loop. All degrees are even, but the graph is not connected, and there is no tour. -/
def twoLoops : Ends (Fin 2) (Fin 2) := ⟨id, id⟩

theorem twoLoops_degree : ∀ v, twoLoops.degree v = 2 := by decide

theorem twoLoops_not_connected : ¬ twoLoops.Connected := fun h => by
  have key : ∀ w, Relation.ReflTransGen (fun x y => ∃ e, (twoLoops.tail e = x ∧ twoLoops.head e = y) ∨
      (twoLoops.tail e = y ∧ twoLoops.head e = x)) 0 w → w = 0 := by
    intro w hw
    induction hw with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨e, ⟨a, b⟩ | ⟨a, b⟩⟩ := h
      · exact (b.symm.trans a).trans ih
      · exact (a.symm.trans b).trans ih
  exact absurd (key 1 (h.2 0 1)) (by decide)

theorem twoLoops_no_tour : IsEmpty twoLoops.Tour := ⟨fun T => by
  obtain ⟨e, o, b, n⟩ := T
  change Fin 2 → Fin 2 at e
  change Fin 2 → Bool at o
  have h0 := n (0 : Fin 2)
  have h : e 0 = e 1 := by
    have h1 := h0
    simp only [twoLoops, at_, id, ite_self] at h1
    exact h1
  exact absurd (b.1 h) (show ¬ (0 : Fin 2) = 1 by decide)⟩

/-! ## General facts on tours -/

section General
variable {V E : Type} [Fintype E] {G : Ends V E}

/-- A tour never uses the same transition twice, even in the smallest graphs. -/
theorem transition_injective (T : G.Tour) :
    Function.Injective fun i => s((T.edge i, T.out i), (T.edge (i + 1), !T.out (i + 1))) := by
  intro i j h
  rcases Sym2.eq_iff.1 h with ⟨a, -⟩ | ⟨a, -⟩
  · exact T.bij.1 (Prod.ext_iff.1 a).1
  · have h1 : i = j + 1 := T.bij.1 (Prod.ext_iff.1 a).1
    have h2 := (Prod.ext_iff.1 a).2
    rw [h1] at h2
    simp at h2

/-- The two edge-ends of a transition are different. -/
theorem transition_ne (T : G.Tour) (i : ZMod (Fintype.card E)) :
    (T.edge i, T.out i) ≠ (T.edge (i + 1), !T.out (i + 1)) := fun h => by
  have h1 : i = i + 1 := T.bij.1 (Prod.ext_iff.1 h).1
  have h2 := (Prod.ext_iff.1 h).2
  rw [← h1] at h2
  simp at h2

/-- The same tour in the opposite direction. -/
def reverse (T : G.Tour) : G.Tour where
  edge i := T.edge (-i)
  out i := !T.out (-i)
  bij := T.bij.comp (Equiv.neg _).bijective
  next i := by
    have h := T.next (-(i + 1))
    rw [show -(i + 1) + 1 = -i by ring] at h
    simpa using h.symm

/-- The transitions do not depend on the direction of a tour. -/
theorem reverse_transitions (T : G.Tour) : (reverse T).transitions = T.transitions := by
  have key : ∀ T : G.Tour, (reverse T).transitions ⊆ T.transitions := by
    rintro T _ ⟨i, rfl⟩
    refine ⟨-(i + 1), ?_⟩
    simp only [reverse, show -(i + 1) + 1 = -i by ring, Bool.not_not]
    exact Sym2.eq_swap
  refine (key T).antisymm ?_
  have h : reverse (reverse T) = T := by
    cases T; simp [reverse]
  calc T.transitions = (reverse (reverse T)).transitions := by rw [h]
    _ ⊆ _ := key _

/-- A tour is not compatible with itself. So the tours in the theorems are really different. -/
theorem not_compatible_self (T : G.Tour) : ¬ T.Compatible T := by
  rw [Tour.Compatible, Set.disjoint_left]
  exact fun h => h ⟨0, rfl⟩ ⟨0, rfl⟩

/-- In every tour, each edge-end `x` has a partner, a different edge-end at the same vertex. -/
theorem partner (T : G.Tour) (x : E × Bool) : ∃ y, y ≠ x ∧ G.at_ y = G.at_ x ∧ s(x, y) ∈ T.transitions := by
  obtain ⟨j, hj⟩ := T.bij.2 x.1
  by_cases ho : T.out j = x.2
  · have e : (T.edge j, T.out j) = x := Prod.ext hj ho
    refine ⟨(T.edge (j + 1), !T.out (j + 1)), ?_, ?_, j, ?_⟩
    · rw [← e]; exact (transition_ne T j).symm
    · rw [← T.next j, e]
    · simp only [e]
  · have e : (T.edge j, !T.out j) = x := Prod.ext hj (by
      revert ho; cases T.out j <;> cases x.2 <;> simp)
    have e' : (T.edge (j - 1 + 1), !T.out (j - 1 + 1)) = x := by rw [sub_add_cancel, e]
    refine ⟨(T.edge (j - 1), T.out (j - 1)), ?_, ?_, j - 1, ?_⟩
    · rw [← e']; exact transition_ne T (j - 1)
    · rw [T.next (j - 1), e']
    · simp only [e']
      exact Sym2.eq_swap

/-- Even degrees are necessary for a tour. -/
theorem even_degree [DecidableEq V] (T : G.Tour) (v : V) : Even (G.degree v) := by
  classical
  let p : ZMod (Fintype.card E) ≃ E := Equiv.ofBijective _ T.bij
  let σ : E ≃ E := (p.symm.trans (Equiv.addRight 1)).trans p
  let o : E → Bool := fun e => T.out (p.symm e)
  have h : ∀ e, G.at_ (e, o e) = G.at_ (σ e, !o (σ e)) := fun e => by
    have h1 : T.edge (p.symm e) = e := p.apply_symm_apply e
    have h2 : p.symm (σ e) = p.symm e + 1 := p.symm_apply_apply _
    have h3 : σ e = T.edge (p.symm e + 1) := rfl
    have h4 := T.next (p.symm e)
    rw [h1] at h4
    simp only [o, h2]
    rw [h3]; exact h4
  have h2 : ∑ e, (if G.at_ (e, !o e) = v then 1 else 0) = ∑ e, if G.at_ (e, o e) = v then 1 else 0 := by
    rw [← Equiv.sum_comp σ]
    exact sum_congr rfl fun e _ => by rw [h]
  refine ⟨∑ e, if G.at_ (e, o e) = v then 1 else 0, ?_⟩
  have h3 : ∑ e, ∑ b, (if G.at_ (e, b) = v then 1 else 0) =
      ∑ e, ((if G.at_ (e, !o e) = v then 1 else 0) + if G.at_ (e, o e) = v then 1 else 0) := by
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    cases o e
    · rfl
    · exact add_comm _ _
  rw [degree, card_filter, Fintype.sum_prod_type, h3, sum_add_distrib, h2]

/-- The trivial upper bound: there are never more than `δ - 1` pairwise compatible tours. -/
theorem upper_bound [DecidableEq V] (v : V) (hv : 0 < G.degree v) {k : ℕ} (T : Fin k → G.Tour)
    (h : ∀ i j, i ≠ j → (T i).Compatible (T j)) : k + 1 ≤ G.degree v := by
  classical
  obtain ⟨x, hx⟩ := card_pos.mp hv
  have hx' := (mem_filter.mp hx).2
  choose y hy hyv hyt using fun i => partner (T i) x
  have inj : Function.Injective y := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.mp (h i j hne) (hyt i) (hij ▸ hyt j)
  have hc : (univ.image y).card = k := by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have hn : x ∉ univ.image y := fun hm => by
    obtain ⟨i, -, hi⟩ := mem_image.mp hm
    exact hy i hi
  calc k + 1 = (insert x (univ.image y)).card := by rw [card_insert_of_notMem hn, hc]
    _ ≤ _ := card_le_card fun z hz => by
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · obtain ⟨i, -, rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨mem_univ _, (hyv i).trans hx'⟩

/-- In a simple graph, tours are compatible if and only if no two edges are consecutive in both. This is the definition in the
abstract of Fleischner, Hilton and Jackson. -/
theorem compatible_iff_edges (loopless : ∀ e, G.tail e ≠ G.head e)
    (simple : ∀ e f, s(G.tail e, G.head e) = s(G.tail f, G.head f) → e = f) (T T' : G.Tour) :
    T.Compatible T' ↔ ∀ i j, s(T.edge i, T.edge (i + 1)) ≠ s(T'.edge j, T'.edge (j + 1)) := by
  have ends : ∀ e f a b a' b', e ≠ f → G.at_ (e, a) = G.at_ (f, b) → G.at_ (e, a') = G.at_ (f, b') → a = a' ∧ b = b' := by
    intro e f a b a' b' hef h h'
    have l := loopless e
    have l' := loopless f
    have s1 : ¬ (G.tail e = G.tail f ∧ G.head e = G.head f) := fun c => hef (simple e f (by rw [c.1, c.2]))
    have s2 : ¬ (G.tail e = G.head f ∧ G.head e = G.tail f) := fun c => hef (simple e f (by rw [c.1, c.2, Sym2.eq_swap]))
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp only [at_, if_true, if_false, Bool.false_eq_true] at h h' <;>
      first | exact ⟨rfl, rfl⟩ | (exfalso; clear loopless simple; grind)
  have ne : ∀ (T : G.Tour) i, T.edge i ≠ T.edge (i + 1) := fun T i h => by
    have h1 : i = i + 1 := T.bij.1 h
    have h2 := T.next i
    rw [← h1] at h2
    have l := loopless (T.edge i)
    cases ho : T.out i <;> simp [at_, ho] at h2
    · exact l h2
    · exact l h2.symm
  constructor
  · intro h i j e
    refine Set.disjoint_left.1 h ⟨i, rfl⟩ ⟨j, ?_⟩
    have n := T.next i
    have n' := T'.next j
    rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
    · rw [← a, ← b] at n'
      obtain ⟨c, d⟩ := ends _ _ _ _ _ _ (ne T i) n n'
      dsimp only
      rw [← a, ← b, c, d]
    · rw [← a, ← b] at n'
      obtain ⟨c, d⟩ := ends _ _ _ _ _ _ (ne T i) n n'.symm
      dsimp only
      rw [← a, ← b, ← c, ← d, Sym2.eq_swap]
  · intro h
    rw [Tour.Compatible, Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, e⟩
    exact h i j (congrArg (Sym2.map Prod.fst) e).symm

/-! ## Lists -/

/-- The version with lists contains the one in which all lists are known in advance. -/
theorem Online.lists {b k : ℕ} {used : Set (Sym2 (E × Bool))} (h : G.Online b k used) (L : Fin k → Set (Sym2 (E × Bool)))
    (hL : ∀ i, IsList b (L i)) : ∃ T : Fin k → G.Tour, (∀ i, Disjoint (T i).transitions used) ∧
      (∀ i, Disjoint (T i).transitions (L i)) ∧ ∀ i j, i ≠ j → (T i).Compatible (T j) := by
  induction k generalizing used with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨t, t1, t2, t3⟩ := h (L 0) (hL 0)
    obtain ⟨T, a, l, c⟩ := ih t3 (fun i => L i.succ) (fun i => hL i.succ)
    refine ⟨Fin.cons t T, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.cases t1 (fun i => ?_) i
      exact (a i).mono_right Set.subset_union_left
    · exact Fin.cases t2 l i
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact ((a j).mono_right Set.subset_union_right).symm
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (a i).mono_right Set.subset_union_right
        | succ j => exact c i j fun e => hij (e ▸ rfl)

end General

/-- Lists are a real restriction: in the triangle, one forbidden transition excludes every tour. -/
theorem triangle_not_online : ¬ triangle.Online 1 1 ∅ := fun h => by
  obtain ⟨T, -, h2, -⟩ := h {s((0, true), (1, false))} (fun x => by
    refine le_trans (Set.encard_le_encard (t := {s((0, true), (1, false))}) fun t ht => ht.1) ?_
    simp)
  obtain ⟨y, y1, y2, y3⟩ := partner T (0, true)
  have hy : y = (1, false) := by
    revert y1 y2
    clear y3
    revert y; decide
  exact Set.disjoint_left.1 h2 y3 (by rw [hy]; rfl)

/-! ## The hypotheses can be satisfied for every minimum degree -/

/-- One vertex with `n` loops. -/
def loops (n : ℕ) : Ends Unit (Fin n) := ⟨fun _ => (), fun _ => ()⟩

theorem loops_connected (n : ℕ) : (loops n).Connected := ⟨⟨()⟩, fun _ _ => Relation.ReflTransGen.refl⟩

theorem loops_degree (n : ℕ) (v : Unit) : (loops n).degree v = 2 * n := by
  rw [degree, filter_true_of_mem fun _ _ => rfl, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

theorem loops_outDegree (n : ℕ) (v : Unit) : (loops n).outDegree v = n := by
  rw [outDegree, filter_true_of_mem fun _ _ => rfl, card_univ, Fintype.card_fin]

theorem loops_inDegree (n : ℕ) (v : Unit) : (loops n).inDegree v = n := by
  rw [inDegree, filter_true_of_mem fun _ _ => rfl, card_univ, Fintype.card_fin]

/-- The complete graph on `n` vertices. -/
def complete (n : ℕ) : Ends (Fin n) {p : Fin n × Fin n // p.1 < p.2} := ⟨fun p => p.1.1, fun p => p.1.2⟩

theorem complete_loopless (n : ℕ) (e) : (complete n).tail e ≠ (complete n).head e := e.2.ne

theorem complete_simple (n : ℕ) (e f) (h : s((complete n).tail e, (complete n).head e) = s((complete n).tail f, (complete n).head f)) :
    e = f := by
  obtain ⟨⟨a, b⟩, hab⟩ := e
  obtain ⟨⟨c, d⟩, hcd⟩ := f
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · simp only [complete] at h1 h2 hab hcd
    subst h1 h2
    exact absurd hab hcd.asymm

theorem complete_connected {n : ℕ} (hn : 0 < n) : (complete n).Connected := by
  refine ⟨⟨⟨0, hn⟩⟩, fun u v => ?_⟩
  rcases lt_trichotomy u v with h | h | h
  · exact .single ⟨⟨(u, v), h⟩, Or.inl ⟨rfl, rfl⟩⟩
  · rw [h]
  · exact .single ⟨⟨(v, u), h⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem complete_degree (n : ℕ) (v : Fin n) : (complete n).degree v = n - 1 := by
  have hc : (univ.filter fun w : Fin n => w ≠ v).card = n - 1 := by
    rw [filter_ne', card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  rw [← hc, degree]
  symm
  refine card_bij (fun w hw => if h : w < v then (⟨(w, v), h⟩, true) else
    (⟨(v, w), lt_of_le_of_ne (not_lt.1 h) (mem_filter.1 hw).2.symm⟩, false)) ?_ ?_ ?_
  · intro w hw
    rw [mem_filter]
    by_cases h : w < v <;> simp [h, complete, at_]
  · intro w hw w' hw' e
    by_cases h : w < v <;> by_cases h' : w' < v <;> simp [h, h'] at e
    · exact e
    · exact e
  · rintro ⟨⟨⟨a, b⟩, hab⟩, o⟩ hh
    have hh' := (mem_filter.1 hh).2
    cases o
    · simp only [complete, at_, Bool.false_eq_true, if_false] at hh'
      subst hh'
      exact ⟨b, mem_filter.2 ⟨mem_univ _, hab.ne'⟩, by simp [not_lt.2 (le_of_lt hab)]⟩
    · simp only [complete, at_, if_true] at hh'
      subst hh'
      exact ⟨a, mem_filter.2 ⟨mem_univ _, hab.ne⟩, by simp [show a < b from hab]⟩

/-- The first theorem is not empty: for every `m` it gives `m` pairwise compatible tours of some complete graph. -/
theorem complete_tours (h : UndirectedTheorem) (m : ℕ) :
    ∃ n, ∃ T : Fin m → (complete n).Tour, ∀ i j, i ≠ j → (T i).Compatible (T j) := by
  obtain ⟨C, hC⟩ := h
  have key := hC _ _ (complete (2 * (m + C) + 1)) (complete_connected (by omega))
    (fun v => by rw [complete_degree]; exact ⟨m + C, by omega⟩) (m + C) (fun v => by rw [complete_degree]; omega)
  rw [Nat.add_sub_cancel] at key
  exact ⟨_, key⟩

/-- The same for digraphs, with one vertex and many loops. -/
theorem loops_diTours (h : DirectedTheorem) (m : ℕ) :
    ∃ n, ∃ T : Fin m → (loops n).DiTour, ∀ i j, i ≠ j → (T i).Compatible (T j) := by
  obtain ⟨C, hC⟩ := h
  have key := hC _ _ (loops (m + C)) (loops_connected _)
    (fun v => by rw [loops_inDegree, loops_outDegree]) (m + C) (fun v => by rw [loops_outDegree])
  rw [Nat.add_sub_cancel] at key
  exact ⟨_, key⟩

end CompatibleTours.Tests
