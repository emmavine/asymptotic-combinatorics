module

public import RuskeySavage.Statement

@[expose] public section

/-!
# Checks on the statement

What the conclusion contains (`extendsToHC_iff_explicit`), why small dimensions are excluded (`two_le_of_extends`), and the
cases of the empty matching, of perfect matchings (Fink's theorem) and of the dimensions two and three.
-/

namespace Combined

open Finset SimpleGraph RuskeySavage

/-- The conclusion does give a cycle of length `2^n` that visits every vertex exactly once (the starting
point is not counted twice) and contains all the edges of `M`. -/
theorem extendsToHC_iff_explicit {n : ℕ} {M : Finset (Sym2 (V n))} :
    ExtendsToHC (Q n) M ↔ ∃ (u : V n) (p : (Q n).Walk u u), p.IsCycle ∧ p.length = 2 ^ n ∧
      (∀ v, p.support.tail.count v = 1) ∧ ∀ e ∈ M, e ∈ p.edges := by
  rw [extendsToHC_iff]
  constructor
  · rintro ⟨u, p, hp, hM⟩
    refine ⟨u, p, hp.isCycle, ?_,
      (Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.1 hp).2, hM⟩
    rw [hp.length_eq]
    simp
  · rintro ⟨u, p, hc, -, hs, hM⟩
    exact ⟨u, p, Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.2 ⟨hc, hs⟩, hM⟩

/-- The bound `2 ≤ n` is necessary: in dimension `0` or `1` nothing extends. -/
theorem two_le_of_extends {n : ℕ} {M : Finset (Sym2 (V n))} (h : ExtendsToHC (Q n) M) :
    2 ≤ n := by
  obtain ⟨u, p, hc, hl, -, -⟩ := extendsToHC_iff_explicit.1 h
  have h3 := hc.three_le_length
  rw [hl] at h3
  by_contra hn
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> norm_num at h3

/-- The empty matching is a matching. -/
theorem isMatchingOf_empty (n : ℕ) : IsMatchingOf (Q n) ∅ :=
  ⟨fun e he => absurd he (notMem_empty e), fun v => by simp [deg]⟩

/-! ### Perfect matchings and the empty matching, any dimension `n ≥ 2` (by Fink's theorem) -/

/-- The matching of all the edges of direction `j`. -/
def dirMatching {n : ℕ} (j : Fin n) : Finset (Sym2 (V n)) :=
  univ.image fun v => s(v, RuskeySavage.flip j v)

theorem dirMatching_perfect {n : ℕ} (j : Fin n) : IsPerfectMatchingOf (Q n) (dirMatching j) := by
  have h1 : ∀ v, deg (dirMatching j) v = 1 := by
    intro v
    unfold deg
    rw [card_eq_one]
    refine ⟨s(v, RuskeySavage.flip j v), ?_⟩
    ext e
    simp only [dirMatching, mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨w, rfl⟩, hv⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · rfl
      · rw [RuskeySavage.flip_flip, Sym2.eq_swap]
    · rintro rfl
      exact ⟨⟨v, rfl⟩, Sym2.mem_mk_left _ _⟩
  refine ⟨⟨fun e he => ?_, fun v => (h1 v).le⟩, h1⟩
  obtain ⟨v, -, rfl⟩ := mem_image.1 he
  exact edge_flip_mem j v

/-- Every perfect matching of `Q_n`, `n ≥ 2`, extends (Fink). -/
theorem perfect_extends {n : ℕ} (hn : 2 ≤ n) {P : Finset (Sym2 (V n))}
    (hP : IsPerfectMatchingOf (Q n) P) : ExtendsToHC (Q n) P := by
  have hP' : IsPerfectMatchingOn ⊤ univ P :=
    ⟨⟨fun e he => ⟨by simpa using not_isDiag_of_edge (hP.1.1 e he), fun v _ => mem_univ v⟩, hP.1.2⟩,
      fun v _ => hP.2 v⟩
  obtain ⟨C, hC, hPC, hCQ⟩ := finkThm n hn P hP'
  refine ⟨C, ⟨fun e he => ⟨?_, fun v _ => mem_univ v⟩, hC.2⟩, hPC⟩
  by_cases h : e ∈ P
  · exact hP.1.1 e h
  · exact hCQ e he h

/-- Empty matching: `Q_n` is Hamiltonian for `n ≥ 2`. -/
theorem empty_extends {n : ℕ} (hn : 2 ≤ n) : ExtendsToHC (Q n) ∅ :=
  ExtendsToHC.mono (perfect_extends hn (dirMatching_perfect ⟨0, by omega⟩)) (empty_subset _)

/-! ### Dimension 2, direct check -/

/-- The four edges of `Q_2`. -/
def square : Finset (Sym2 (V 2)) :=
  {s(![false, false], ![true, false]), s(![true, false], ![true, true]),
    s(![true, true], ![false, true]), s(![false, true], ![false, false])}

/-- Reachability along a list whose consecutive pairs are in `F`. -/
theorem reach_of_chain {α : Type*} [Fintype α] [DecidableEq α] {F : Finset (Sym2 α)} :
    ∀ (a : α) (l : List α), (a :: l).IsChain (fun x y => s(x, y) ∈ F) → ∀ x ∈ a :: l, Reach F a x
  | a, [], _, x, hx => by
    rw [List.mem_singleton.1 hx]
    exact Reachable.refl _
  | a, b :: l, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Reachable.refl _
    · exact (Components.reach_of_pair_mem h.1).trans' (reach_of_chain b l h.2 x hx)

theorem isHamCycleOn_of_chain {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {F : Finset (Sym2 α)} (a : α) (l : List α) (hG : ∀ e ∈ F, e ∈ G.edgeSet)
    (h2 : ∀ v, deg F v = 2) (hl : ∀ v, v ∈ a :: l)
    (hc : (a :: l).IsChain (fun x y => s(x, y) ∈ F)) : IsHamCycleOn G univ F :=
  ⟨fun e he => ⟨hG e he, fun v _ => mem_univ v⟩, fun v _ => h2 v, fun u _ v _ =>
    (reach_of_chain a l hc u (hl u)).symm'.trans' (reach_of_chain a l hc v (hl v))⟩

theorem square_isHamCycle : IsHamCycleOn (Q 2) univ square :=
  isHamCycleOn_of_chain ![false, false] [![true, false], ![true, true], ![false, true]]
    (by decide) (by decide) (by decide) (by decide)

/-- **Check in dimension 2.** Every matching of `Q_2` extends. -/
theorem all_matchings_Q2 : ∀ M : Finset (Sym2 (V 2)), IsMatchingOf (Q 2) M →
    ExtendsToHC (Q 2) M := by
  intro M hM
  have hall : ∀ e : Sym2 (V 2), e ∈ (Q 2).edgeSet → e ∈ square := by decide
  exact ⟨square, square_isHamCycle, fun e he => hall e (hM.1 e he)⟩

/-! ### Dimension 3, a maximal matching that is not perfect -/

/-- Three edges of different directions, two antipodal uncovered vertices. -/
def exampleMatching : Finset (Sym2 (V 3)) :=
  {s(![false, false, false], ![true, false, false]),
    s(![false, true, false], ![false, true, true]), s(![true, false, true], ![true, true, true])}

/-- A Hamiltonian cycle that contains it. -/
def exampleCycle : Finset (Sym2 (V 3)) :=
  {s(![false, false, false], ![true, false, false]), s(![true, false, false], ![true, true, false]),
    s(![true, true, false], ![true, true, true]), s(![true, true, true], ![true, false, true]),
    s(![true, false, true], ![false, false, true]), s(![false, false, true], ![false, true, true]),
    s(![false, true, true], ![false, true, false]), s(![false, true, false], ![false, false, false])}

theorem exampleMatching_isMatching : IsMatchingOf (Q 3) exampleMatching :=
  ⟨by decide, by decide⟩

/-- The matching leaves exactly two uncovered vertices. -/
theorem exampleMatching_uncovered :
    uncovered exampleMatching = {![false, false, true], ![true, true, false]} := by decide

/-- No edge can be added to it. -/
theorem exampleMatching_maximal : IsMaximalMatchingOf (Q 3) exampleMatching := by
  refine ⟨exampleMatching_isMatching, ?_⟩
  unfold IsMatchingOf
  decide

theorem exampleMatching_extends : ExtendsToHC (Q 3) exampleMatching :=
  ⟨exampleCycle,
    isHamCycleOn_of_chain ![false, false, false]
      [![true, false, false], ![true, true, false], ![true, true, true], ![true, false, true],
        ![false, false, true], ![false, true, true], ![false, true, false]]
      (by decide) (by decide) (by decide) (by decide),
    by decide⟩

/-- Negative check: the star of `Q_2` at the origin is not a matching. -/
theorem star_not_matching : ¬ IsMatchingOf (Q 2)
    {s(![false, false], ![true, false]), s(![false, false], ![false, true])} := by
  intro h
  exact absurd (h.2 ![false, false]) (by decide)

end Combined
