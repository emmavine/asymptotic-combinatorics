module

public import RuskeySavage.Statements.ForestReserveGrid

@[expose] public section

/-!
# The lemma on extreme ranks: elementary facts

The data of `StepExtremes` are bundled in `Ctx`. Only the combinatorial fields of `RankData` are used.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Combined.Extremes

open Finset SimpleGraph RuskeySavage

/-- The data of `StepExtremes`. -/
structure Ctx (n : ℕ) where
  c : ℝ
  C : ℝ
  M : Finset (Sym2 (V n))
  f : Sym2 (V n) → ℝ
  G₀ : Sym2 (V n) → ℝ
  B : Sym2 (V n) → ℝ
  Sat : Finset (V n)
  k : V n → ℝ
  G : Finset (Sym2 (V n))
  max : IsMaximalMatchingOf (Q n) M
  data : RankData c C M f G₀ B Sat k
  sub : G ⊆ wsupp (fun e => f e - movedW M k f e)
  deg_le : ∀ v, deg G v ≤ bdem M v

variable {n : ℕ} (X : Ctx n)

lemma mem_supp {Y : Sym2 (V n) → ℝ} {e : Sym2 (V n)} : e ∈ wsupp Y ↔ Y e ≠ 0 := by
  classical
  unfold wsupp
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- The graph `M ∪ G`. -/
abbrev Ctx.F : Finset (Sym2 (V n)) := X.M ∪ X.G

lemma even_of_adj {x y : V n} (h : (Q n).Adj x y) : IsEvenV x ↔ ¬ IsEvenV y := by
  obtain ⟨i, rfl⟩ := adj_iff_flip.1 h
  have h := CubeParity.even_flip i x
  tauto

lemma freeE_parity {M : Finset (Sym2 (V n))} {x y : V n} (h : s(x, y) ∈ freeE M) :
    IsEvenV x ↔ ¬ IsEvenV y :=
  even_of_adj (mem_freeE.1 h).1

lemma Ctx.mem_G {x y : V n} (h : s(x, y) ∈ X.G) :
    X.f s(x, y) ≠ 0 ∧ ¬ IsMoved X.M X.k s(x, y) := by
  have h' := mem_supp.1 (X.sub h)
  unfold movedW at h'
  by_cases hm : IsMoved X.M X.k s(x, y)
  · rw [if_pos hm, sub_self] at h'
    exact absurd rfl h'
  · rw [if_neg hm, sub_zero] at h'
    exact ⟨h', hm⟩

lemma Ctx.G_free {x y : V n} (h : s(x, y) ∈ X.G) : s(x, y) ∈ freeE X.M :=
  X.data.f_weight.mem_of_ne (X.mem_G h).1

lemma Ctx.G_parity {x y : V n} (h : s(x, y) ∈ X.G) : IsEvenV x ↔ ¬ IsEvenV y :=
  freeE_parity (X.G_free h)

/-- A free edge of the support of `f` joins two vertices of the same rank. -/
lemma Ctx.rank_eq_of_f {x y : V n} (h : s(x, y) ∈ freeE X.M) (hf : X.f s(x, y) ≠ 0) :
    X.k x = X.k y := by
  have hp := freeE_parity h
  by_cases hx : IsEvenV x
  · exact ((X.data.rank_free x y h hx (hp.1 hx)).2 hf).symm
  · have hy : IsEvenV y := by tauto
    rw [Sym2.eq_swap] at h hf
    exact (X.data.rank_free y x h hy hx).2 hf

lemma Ctx.G_rank {x y : V n} (h : s(x, y) ∈ X.G) : X.k x = X.k y :=
  X.rank_eq_of_f (X.G_free h) (X.mem_G h).1

/-- An edge of `G` is not transferred. -/
lemma Ctx.G_level {x y : V n} (h : s(x, y) ∈ X.G) (hx : x ∈ levelEnds X.M X.k) :
    y ∉ levelEnds X.M X.k ∧ y ∉ holes X.M :=
  ⟨fun hy => (X.mem_G h).2 ⟨x, y, rfl, hx, Or.inl hy⟩,
    fun hy => (X.mem_G h).2 ⟨x, y, rfl, hx, Or.inr hy⟩⟩

lemma Ctx.M_deg (v : V n) : deg X.M v ≤ 1 := X.max.1.2 v

lemma Ctx.M_adj {x y : V n} (h : s(x, y) ∈ X.M) : (Q n).Adj x y := X.max.1.1 _ h

lemma Ctx.M_parity {x y : V n} (h : s(x, y) ∈ X.M) : IsEvenV x ↔ ¬ IsEvenV y :=
  even_of_adj (X.M_adj h)

lemma Ctx.hole_iff {v : V n} : v ∈ holes X.M ↔ deg X.M v = 0 := by
  simp [uncovered]

lemma Ctx.not_hole_of_mem {x y : V n} (h : s(x, y) ∈ X.M) : x ∉ holes X.M := by
  rw [X.hole_iff]
  exact (CubeParity.deg_pos_of h (Sym2.mem_mk_left x y)).ne'

lemma Ctx.exists_partner {v : V n} (h : v ∉ holes X.M) : ∃ w, s(v, w) ∈ X.M := by
  rw [X.hole_iff] at h
  obtain ⟨e, he, hv⟩ := deg_pos_iff.1 (Nat.pos_of_ne_zero h)
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
  exact ⟨w, he⟩

lemma Ctx.partner_unique {x y z : V n} (hy : s(x, y) ∈ X.M) (hz : s(x, z) ∈ X.M) : y = z := by
  by_contra h
  exact CubeParity.not_two_edges X.M_deg hy hz h

lemma Ctx.level_of_mem {x y : V n} (h : s(x, y) ∈ X.M) (hk : X.k x = X.k y) :
    x ∈ levelEnds X.M X.k := by
  simp only [levelEnds, mem_filter, mem_univ, true_and]
  exact ⟨y, h, hk⟩

lemma Ctx.level_both {x y : V n} (h : s(x, y) ∈ X.M) (hk : X.k x = X.k y) :
    x ∈ levelEnds X.M X.k ∧ y ∈ levelEnds X.M X.k :=
  ⟨X.level_of_mem h hk, X.level_of_mem (by rwa [Sym2.eq_swap]) hk.symm⟩

lemma Ctx.rank_of_level {x y : V n} (h : s(x, y) ∈ X.M) (hx : x ∈ levelEnds X.M X.k) :
    X.k x = X.k y := by
  simp only [levelEnds, mem_filter, mem_univ, true_and] at hx
  obtain ⟨w, hw, hk⟩ := hx
  rwa [X.partner_unique h hw]

lemma Ctx.disjoint : Disjoint X.M X.G := by
  rw [Finset.disjoint_right]
  intro e he hM
  induction e using Sym2.ind with
  | h x y => exact (mem_freeE.1 (X.G_free he)).2 hM

lemma Ctx.deg_F (v : V n) : deg X.F v = deg X.M v + deg X.G v :=
  deg_union_of_disjoint X.disjoint v

lemma Ctx.deg_F_le (v : V n) : deg X.F v ≤ 2 := by
  have h1 := X.deg_F v
  have h2 := X.deg_le v
  have h3 := X.M_deg v
  unfold bdem at h2
  omega

lemma Ctx.loopless : IsLoopless X.F := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    have hadj : (Q n).Adj x y := by
      rcases mem_union.1 he with h | h
      · exact X.M_adj h
      · exact (mem_freeE.1 (X.G_free h)).1
    rw [Sym2.mk_isDiag_iff]
    exact hadj.ne

lemma Ctx.reach_M {u x y : V n} (hx : Reach X.F u x) (h : s(x, y) ∈ X.M) : Reach X.F u y :=
  hx.trans' (Components.reach_of_pair_mem (mem_union_left _ h))

lemma Ctx.reach_G {u x y : V n} (hx : Reach X.F u x) (h : s(x, y) ∈ X.G) : Reach X.F u y :=
  hx.trans' (Components.reach_of_pair_mem (mem_union_right _ h))

lemma Ctx.exists_G {v : V n} (h : deg X.G v ≠ 0) : ∃ w, s(v, w) ∈ X.G := by
  obtain ⟨e, he, hv⟩ := deg_pos_iff.1 (Nat.pos_of_ne_zero h)
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
  exact ⟨w, he⟩

lemma Ctx.deg_G_ne {x y : V n} (h : s(x, y) ∈ X.G) : deg X.G x ≠ 0 :=
  (CubeParity.deg_pos_of h (Sym2.mem_mk_left x y)).ne'

/-- In a clean component, a prescription does not go back: its odd end has the smaller rank. -/
lemma Ctx.clean_le {u x y : V n} (hc : CleanComp X.M X.G X.k u) (hx : Reach X.F u x)
    (h : s(x, y) ∈ X.M) (hodd : ¬ IsEvenV x) : X.k x ≤ X.k y := by
  have hp := X.M_parity h
  have hy : IsEvenV y := by tauto
  by_contra hlt
  refine hc.1 y ?_ (X.reach_M hx h)
  simp only [specialEnds, mem_filter, mem_univ, true_and]
  exact ⟨y, x, by rwa [Sym2.eq_swap], hy, hodd, not_le.1 hlt, Or.inl rfl⟩

/-- Same statement read from the even end. -/
lemma Ctx.clean_ge {u x y : V n} (hc : CleanComp X.M X.G X.k u) (hx : Reach X.F u x)
    (h : s(x, y) ∈ X.M) (heven : IsEvenV x) : X.k y ≤ X.k x := by
  have hp := X.M_parity h
  have h' : s(y, x) ∈ X.M := by rwa [Sym2.eq_swap]
  exact X.clean_le hc (X.reach_M hx h) h' (hp.1 heven)

end Combined.Extremes
