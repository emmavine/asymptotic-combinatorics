module

public import CircularSchedules.Statement

/-!
# Tests of the definitions: `N = 4` and `N = 6`

There every two rounds of every one-factorization are compatible, so `Γ(F)` is complete, the rounds have a circular order, and
they can be grouped after the omission of any round. For `N = 4` there is exactly one circular order.
-/

@[expose] public section

namespace CircularSchedules
open Finset Sequential

variable {N : ℕ}

lemma twoRounds_adj {σ τ : Equiv.Perm (Fin N)} {u v : Fin N} (h : u ≠ v) (e : σ u = v ∨ τ u = v) :
    (twoRounds σ τ).Adj u v := (SimpleGraph.fromRel_adj _ _ _).2 ⟨h, .inl e⟩

lemma ham4 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hV : Fintype.card V = 4) (a b c d : V)
    (nd : [a, b, c, d].Nodup) (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) : G.IsHamiltonian := by
  intro _
  refine ⟨a, .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
    and_true] at nd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := nd
  refine ⟨?_, by simp [hV]⟩
  simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def, n1, n2, n3, n4, n5, n6, Ne.symm n1, Ne.symm n2,
    Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6]

lemma ham6 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hV : Fintype.card V = 6) (a b c d e f : V)
    (nd : [a, b, c, d, e, f].Nodup) (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e f)
    (h6 : G.Adj f a) : G.IsHamiltonian := by
  intro _
  refine ⟨a, .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 .nil))))), ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
    and_true] at nd
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := nd
  refine ⟨?_, by simp [hV]⟩
  simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13,
    n14, n15, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5, Ne.symm n6, Ne.symm n7, Ne.symm n8, Ne.symm n9,
    Ne.symm n10, Ne.symm n11, Ne.symm n12, Ne.symm n13, Ne.symm n14, Ne.symm n15]

/-- Two disjoint perfect matchings of 4 points form a 4-cycle. -/
lemma two4 {σ τ : Equiv.Perm (Fin 4)} (hσ : IsMatching σ) (hτ : IsMatching τ) (h : ∀ v, σ v ≠ τ v) :
    (twoRounds σ τ).IsHamiltonian := by
  have s1 := hσ.1; have s2 := hσ.2; have t1 := hτ.1; have t2 := hτ.2
  have e : τ (σ (τ (σ 0))) = 0 := by
    have key : ∀ σ : Equiv.Perm (Fin 4), IsMatching σ → σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ σ = Equiv.swap 0 3 * Equiv.swap 1 2 := by unfold IsMatching; decide
    rcases key σ hσ with rfl | rfl | rfl <;> rcases key τ hτ with rfl | rfl | rfl <;> decide
  have a3 : σ (τ (σ 0)) = τ 0 := by rw [← t2 (σ (τ (σ 0))), e]
  have nd : [0, σ 0, τ (σ 0), σ (τ (σ 0))].Nodup := by
    have b1 := s1 0; have b2 := t1 (σ 0); have b3 := s1 (τ (σ 0)); have b4 := t1 0
    have b5 := h 0
    have b6 : τ (σ 0) ≠ 0 := fun q => b5 (by rw [← t2 (σ 0), q])
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨b1.symm, b6.symm, by rw [a3]; exact b4.symm⟩, ⟨b2.symm, by rw [a3]; exact b5⟩, b3.symm⟩
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
    and_true] at nd'
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := nd'
  exact ham4 (by simp) _ _ _ _ nd (twoRounds_adj n1 (.inl rfl)) (twoRounds_adj n4 (.inr rfl)) (twoRounds_adj n6 (.inl rfl))
    (twoRounds_adj (Ne.symm n3) (.inr e))

lemma no_seven (l : List (Fin 6)) (h : l.Nodup) (h7 : l.length = 7) : False := by
  have := h.length_le_card
  rw [h7, Fintype.card_fin] at this; omega

lemma walk6 {σ τ : Equiv.Perm (Fin 6)} (hσ : IsMatching σ) (hτ : IsMatching τ) (h : ∀ v, σ v ≠ τ v) :
    [0, σ 0, τ (σ 0), σ (τ (σ 0)), τ (σ (τ (σ 0))), σ (τ (σ (τ (σ 0))))].Nodup ∧ τ (σ (τ (σ (τ (σ 0))))) = 0 := by
  obtain ⟨s1, s2⟩ := hσ
  obtain ⟨t1, t2⟩ := hτ
  generalize ha : σ 0 = a
  generalize hb : τ a = b
  generalize hc : σ b = c
  generalize hd : τ c = d
  generalize he : σ d = e
  have sa : σ a = 0 := by rw [← ha, s2]
  have tb : τ b = a := by rw [← hb, t2]
  have sc : σ c = b := by rw [← hc, s2]
  have td : τ d = c := by rw [← hd, t2]
  have se : σ e = d := by rw [← he, s2]
  have a0 : a ≠ 0 := ha ▸ s1 0
  have ba : b ≠ a := hb ▸ t1 a
  have b0 : b ≠ 0 := fun q => h a (by rw [sa, hb, q])
  have cb : c ≠ b := hc ▸ s1 b
  have c0 : c ≠ 0 := fun q => ba (by rw [← sc, q, ha])
  have ca : c ≠ a := fun q => b0 (by rw [← sc, q, sa])
  have dc : d ≠ c := hd ▸ t1 c
  have da : d ≠ a := fun q => cb (by rw [← td, q, hb])
  have db : d ≠ b := fun q => ca (by rw [← td, q, tb])
  have d0 : d ≠ 0 := by
    intro q
    obtain ⟨x, x0, xa, xb, xc⟩ : ∃ x : Fin 6, x ≠ 0 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
      clear * -
      revert a b c; decide
    have t0 : τ 0 = c := by rw [← q, td]
    have y (z) (hz : σ x = z) : σ z = x := by rw [← hz, s2]
    have y' (z) (hz : τ x = z) : τ z = x := by rw [← hz, t2]
    refine no_seven [0, a, b, c, x, σ x, τ x] ?_ rfl
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨a0.symm, b0.symm, c0.symm, x0.symm, fun r => xa ?_, fun r => xc ?_⟩, ⟨ba.symm, ca.symm, xa.symm, fun r => x0 ?_, fun r => xb ?_⟩,
      ⟨cb.symm, xb.symm, fun r => xc ?_, fun r => xa ?_⟩, ⟨xc.symm, fun r => xb ?_, fun r => x0 ?_⟩, ⟨(s1 x).symm, (t1 x).symm⟩, h x⟩
    · rw [← y _ r.symm, ha]
    · rw [← y' _ r.symm, t0]
    · rw [← y _ r.symm, sa]
    · rw [← y' _ r.symm, hb]
    · rw [← y _ r.symm, hc]
    · rw [← y' _ r.symm, tb]
    · rw [← y _ r.symm, sc]
    · rw [← y' _ r.symm, hd, q]
  have ed : e ≠ d := he ▸ s1 d
  have e0 : e ≠ 0 := fun q => da (by rw [← se, q, ha])
  have ea : e ≠ a := fun q => d0 (by rw [← se, q, sa])
  have eb : e ≠ b := fun q => dc (by rw [← se, q, hc])
  have ec : e ≠ c := fun q => db (by rw [← se, q, sc])
  have nd : [0, a, b, c, d, e].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨a0.symm, b0.symm, c0.symm, d0.symm, e0.symm⟩, ⟨ba.symm, ca.symm, da.symm, ea.symm⟩, ⟨cb.symm, db.symm, eb.symm⟩,
      ⟨dc.symm, ec.symm⟩, ed.symm⟩
  refine ⟨nd, ?_⟩
  by_contra f0
  refine no_seven (τ e :: [0, a, b, c, d, e]) (List.nodup_cons.2 ⟨?_, nd⟩) rfl
  have y' (z) (hz : τ e = z) : τ z = e := by rw [← hz, t2]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨f0, fun r => eb (by rw [← y' _ r, hb]), fun r => ea (by rw [← y' _ r, tb]), fun r => ed (by rw [← y' _ r, hd]),
    fun r => ec (by rw [← y' _ r, td]), t1 e⟩

/-- Two disjoint perfect matchings of 6 points form a 6-cycle. -/
lemma two6 {σ τ : Equiv.Perm (Fin 6)} (hσ : IsMatching σ) (hτ : IsMatching τ) (h : ∀ v, σ v ≠ τ v) :
    (twoRounds σ τ).IsHamiltonian := by
  obtain ⟨nd, e⟩ := walk6 hσ hτ h
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
    and_true] at nd'
  obtain ⟨⟨n1, -, -, -, n5⟩, ⟨m1, -⟩, ⟨l1, -⟩, ⟨k1, -⟩, j1⟩ := nd'
  exact ham6 (by simp) _ _ _ _ _ _ nd (twoRounds_adj n1 (.inl rfl)) (twoRounds_adj m1 (.inr rfl)) (twoRounds_adj l1 (.inl rfl))
    (twoRounds_adj k1 (.inr rfl)) (twoRounds_adj j1 (.inl rfl)) (twoRounds_adj (Ne.symm n5) (.inr e))

lemma disjoint {F : Fin (N - 1) → Equiv.Perm (Fin N)} (hF : IsOneFactorization F) {i k : Fin (N - 1)} (h : i ≠ k) (v : Fin N) :
    F i v ≠ F k v := fun e => h ((hF.2 v (F i v) ((hF.1 i).1 v).symm).unique rfl e.symm)

theorem compat4 {F : Fin (4 - 1) → Equiv.Perm (Fin 4)} (hF : IsOneFactorization F) : compat F = ⊤ := by
  ext i k
  rw [compat, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  exact ⟨fun h => h.1, fun h => ⟨h, .inl (two4 (hF.1 i) (hF.1 k) (disjoint hF h))⟩⟩

theorem compat6 {F : Fin (6 - 1) → Equiv.Perm (Fin 6)} (hF : IsOneFactorization F) : compat F = ⊤ := by
  ext i k
  rw [compat, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  exact ⟨fun h => h.1, fun h => ⟨h, .inl (two6 (hF.1 i) (hF.1 k) (disjoint hF h))⟩⟩

/-- For `N = 4` and `N = 6` every schedule has a circular order. -/
theorem circle4 {F : Fin (4 - 1) → Equiv.Perm (Fin 4)} (hF : IsOneFactorization F) : (compat F).IsHamiltonian := by
  rw [compat4 hF]
  intro _
  have h01 : (⊤ : SimpleGraph (Fin (4 - 1))).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin (4 - 1))).Adj 1 2 := by decide
  have h20 : (⊤ : SimpleGraph (Fin (4 - 1))).Adj 2 0 := by decide
  refine ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by simp⟩
  simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]

theorem circle6 {F : Fin (6 - 1) → Equiv.Perm (Fin 6)} (hF : IsOneFactorization F) : (compat F).IsHamiltonian := by
  rw [compat6 hF]
  intro _
  have h01 : (⊤ : SimpleGraph (Fin (6 - 1))).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin (6 - 1))).Adj 1 2 := by decide
  have h23 : (⊤ : SimpleGraph (Fin (6 - 1))).Adj 2 3 := by decide
  have h34 : (⊤ : SimpleGraph (Fin (6 - 1))).Adj 3 4 := by decide
  have h40 : (⊤ : SimpleGraph (Fin (6 - 1))).Adj 4 0 := by decide
  refine ⟨0, .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h40 .nil)))), ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, by simp⟩
  simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]

/-- For `N = 4` and `N = 6` the rounds can be grouped after the omission of any one of them. -/
theorem grouped4 {F : Fin (4 - 1) → Equiv.Perm (Fin 4)} (hF : IsOneFactorization F) (i : Fin (4 - 1)) : GroupedWithout F i := by
  unfold GroupedWithout
  rw [compat4 hF]
  simp only [SimpleGraph.top_adj]
  revert i; decide +kernel

theorem grouped6 {F : Fin (6 - 1) → Equiv.Perm (Fin 6)} (hF : IsOneFactorization F) (i : Fin (6 - 1)) : GroupedWithout F i := by
  unfold GroupedWithout
  rw [compat6 hF]
  simp only [SimpleGraph.top_adj]
  fin_cases i
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 3 4, by decide⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 3 4, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 3 4, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 4, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩

/-- For `N = 4` there is exactly one circular order. -/
theorem count4 {F : Fin (4 - 1) → Equiv.Perm (Fin 4)} (hF : IsOneFactorization F) : circularOrders F = 1 := by
  unfold circularOrders
  rw [Set.ncard_eq_one]
  refine ⟨{s(0, 1), s(1, 2), s(2, 0)}, Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · rw [compat4 hF]
    have h01 : (⊤ : SimpleGraph (Fin (4 - 1))).Adj 0 1 := by decide
    have h12 : (⊤ : SimpleGraph (Fin (4 - 1))).Adj 1 2 := by decide
    have h20 : (⊤ : SimpleGraph (Fin (4 - 1))).Adj 2 0 := by decide
    refine ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_, by simp⟩
    rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
    refine ⟨?_, by simp⟩
    simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  · rintro E ⟨a, p, hp, rfl⟩
    have h1 := SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.1 hp
    have h2 : p.edges.toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup h1.1.edges_nodup, SimpleGraph.Walk.length_edges, h1.2]; simp
    have h3 : p.edges.toFinset ⊆ {s(0, 1), s(1, 2), s(2, 0)} := by
      intro e he
      have := p.edges_subset_edgeSet (List.mem_toFinset.1 he)
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := (SimpleGraph.mem_edgeSet _).1 this |>.ne
        clear * - huv
        revert u v; decide
    exact eq_of_subset_of_card_le h3 (by rw [h2]; decide)

end CircularSchedules
