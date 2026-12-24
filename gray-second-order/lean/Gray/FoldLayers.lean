module

public import Gray.ProductBound
public import Gray.Hypercube

/-!
# Joining layers while keeping the horizontal edges
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace GrayFold

open CycleLists Splicing LadderCycle ProductBound SimpleGraph

variable {W : Type*}

theorem insertBridges {G : SimpleGraph W} {S T : Set W} {l P : List W} {a b p q : W}
    (hl : IsCycOn G S l) (hab : s(a, b) ∈ cE l) (hP : IsPathOn G T P)
    (hp : P.head? = some p) (hq : P.getLast? = some q) (hdisj : Disjoint S T)
    (hap : G.Adj a p) (hqb : G.Adj q b) :
    ∃ l', IsCycOn G (S ∪ T) l' ∧
      (∀ e ∈ cE l', e ∈ cE l ∨ e = s(a, p) ∨ e = s(q, b) ∨ e ∈ pE P) ∧
      (∀ e ∈ cE l, e ≠ s(a, b) → e ∈ cE l') ∧
      (∀ e ∈ pE P, e ∈ cE l') ∧ s(a, p) ∈ cE l' ∧ s(q, b) ∈ cE l' := by
  obtain ⟨l₁, r, hl₁, hE, hform | hform⟩ := exists_rotation hl hab
  · subst hform
    have hcl := cE_cons_append b r a
    obtain ⟨hc, hEe⟩ := insert_wrap hl₁ hP hp hq hdisj hap hqb
    refine ⟨_, hc, fun e he => ?_, fun e he hne => ?_, fun e he => ?_, ?_, ?_⟩
    · rcases (hEe e).mp he with h | h | h | h
      · left; rw [← hE e, hcl]; exact List.mem_append_left _ h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    · rw [← hE e, hcl, List.mem_append, List.mem_singleton] at he
      rcases he with h | h
      · exact (hEe e).mpr (Or.inl h)
      · exact absurd h hne
    · exact (hEe e).mpr (Or.inr (Or.inr (Or.inl he)))
    · exact (hEe _).mpr (Or.inr (Or.inl rfl))
    · exact (hEe _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  · subst hform
    have hcl := cE_cons_append a r b
    have hp' : P.reverse.head? = some q := by rw [List.head?_reverse, hq]
    have hq' : P.reverse.getLast? = some p := by rw [List.getLast?_reverse, hp]
    obtain ⟨hc, hEe⟩ := insert_wrap hl₁ hP.reverse hp' hq' hdisj hqb.symm hap.symm
    refine ⟨_, hc, fun e he => ?_, fun e he hne => ?_, fun e he => ?_, ?_, ?_⟩
    · rcases (hEe e).mp he with h | h | h | h
      · left; rw [← hE e, hcl]; exact List.mem_append_left _ h
      · right; right; left; rw [h, Sym2.eq_swap]
      · rw [pE_reverse, List.mem_reverse] at h; exact Or.inr (Or.inr (Or.inr h))
      · right; left; rw [h, Sym2.eq_swap]
    · rw [← hE e, hcl, List.mem_append, List.mem_singleton] at he
      rcases he with h | h
      · exact (hEe e).mpr (Or.inl h)
      · exact absurd (h.trans Sym2.eq_swap) hne
    · refine (hEe e).mpr (Or.inr (Or.inr (Or.inl ?_)))
      rw [pE_reverse, List.mem_reverse]; exact he
    · exact (hEe _).mpr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
    · exact (hEe _).mpr (Or.inr (Or.inl Sym2.eq_swap))

variable {Y A : Type*} [DecidableEq Y] [DecidableEq A]

lemma horizontal_ne {a b : A} (hab : a ≠ b) (x y : Y) (k : A) (e : Sym2 Y) :
    Sym2.map (·, k) e ≠ s((x, a), (y, b)) := by
  intro he
  have ha : a = k := layer_of_mem_map (e := e) (p := (x, a)) (by rw [he]; simp)
  have hb : b = k := layer_of_mem_map (e := e) (p := (y, b)) (by rw [he]; simp)
  exact hab (ha.trans hb.symm)

def Twice (t : List Y) (l : List (Y × A)) : Prop :=
  ∀ e : Sym2 Y, ∃ a b : A, a ≠ b ∧ ∀ k : A,
    Sym2.map (·, k) e ∈ cE l ↔ e ∈ pE t ∧ (k = a ∨ k = b)

lemma stepTwice {h y : Y} {t : List Y} {a b : A} (hab : a ≠ b)
    {l l' P : List (Y × A)} (hy : y ∉ h :: t) (ht : Twice (h :: t) l)
    (hE : ∀ e ∈ cE l', e ∈ cE l ∨ e = s((h, a), (y, a)) ∨
      e = s((y, b), (h, b)) ∨ e ∈ pE P)
    (hkeep : ∀ e ∈ cE l, e ≠ s((h, a), (h, b)) → e ∈ cE l')
    (ha : s((h, a), (y, a)) ∈ cE l') (hb : s((y, b), (h, b)) ∈ cE l')
    (hP : ∀ k e, Sym2.map (·, k) e ∉ pE P) : Twice (y :: h :: t) l' := by
  intro e
  have he : ∀ k, Sym2.map (·, k) e ∈ cE l' ↔ Sym2.map (·, k) e ∈ cE l ∨
      e = s(y, h) ∧ (k = a ∨ k = b) := by
    intro k
    constructor
    · intro hm
      rcases hE _ hm with hm | hm | hm | hm
      · exact Or.inl hm
      · obtain ⟨hk, he⟩ := map_layer_inj (k' := a) (e' := s(h,y)) hm
        exact Or.inr ⟨he.trans Sym2.eq_swap, Or.inl hk⟩
      · obtain ⟨hk, he⟩ := map_layer_inj (k' := b) (e' := s(y,h)) hm
        exact Or.inr ⟨he, Or.inr hk⟩
      · exact (hP k e hm).elim
    · rintro (hm | ⟨rfl, rfl | rfl⟩)
      · exact hkeep _ hm (horizontal_ne hab _ _ _ _)
      · rw [Sym2.map_mk, Sym2.eq_swap]; exact ha
      · exact hb
  obtain ⟨i, j, hij, hij'⟩ := ht e
  by_cases heq : e = s(y, h)
  · have hn : e ∉ pE (h :: t) := fun hm =>
      hy (mem_of_mem_pE hm (show y ∈ e by rw [heq]; simp))
    exact ⟨a, b, hab, fun k => by rw [he, hij', pE_cons_cons, List.mem_cons]; simp only [hn, false_and, false_or]; simp [heq]⟩
  · exact ⟨i, j, hij, fun k => by rw [he, hij', pE_cons_cons, List.mem_cons]; simp [heq]⟩

theorem ladderTwice (G : SimpleGraph Y) (Sq : SimpleGraph A) {s0 s1 s2 s3 : A}
    (h01 : Sq.Adj s0 s1) (h12 : Sq.Adj s1 s2) (h23 : Sq.Adj s2 s3) (h30 : Sq.Adj s3 s0)
    (hd02 : s0 ≠ s2) (hd13 : s1 ≠ s3) :
    ∀ (t : List Y), t ≠ [] → t.Nodup → t.IsChain G.Adj →
      ∃ l, IsCycOn (G □ Sq) {p | p.1 ∈ t ∧ (p.2 = s0 ∨ p.2 = s1 ∨ p.2 = s2 ∨ p.2 = s3)} l ∧
        (∀ y ∈ t, s((y, s0), (y, s1)) ∈ cE l) ∧
        (∀ h ∈ t.head?, s((h, s1), (h, s2)) ∈ cE l ∨ s((h, s3), (h, s0)) ∈ cE l) ∧ Twice t l
  | [], hne, _, _ => absurd rfl hne
  | [y], _, _, _ => by
    have d01 : s0 ≠ s1 := h01.ne
    have d12 : s1 ≠ s2 := h12.ne
    have d23 : s2 ≠ s3 := h23.ne
    have d30 : s3 ≠ s0 := h30.ne
    refine ⟨[(y, s0), (y, s1), (y, s2), (y, s3)], ⟨?_, ?_, ?_, by simp⟩, ?_, ?_, ?_⟩
    · simp [d01, d12, d23, d30.symm, hd02, hd13, d01.symm, d12.symm, d23.symm, d30]
    · rintro ⟨x, k⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Set.mem_ofPred_eq]
      tauto
    · simp [boxProd_adj, h01, h12, h23, h30]
    · intro z hz
      simp only [List.mem_singleton] at hz
      subst hz
      simp [cE, pE_cons_cons]
    · intro h hh
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
      subst hh
      left
      simp [cE, pE_cons_cons]
    · intro e
      refine ⟨s0, s1, d01, fun k => ?_⟩
      simp [cE, horizontal_ne d01, horizontal_ne d12, horizontal_ne d23, horizontal_ne d30]
  | y :: h :: t, _, hnd, hch => by
    have d01 : s0 ≠ s1 := h01.ne
    have d30 : s3 ≠ s0 := h30.ne
    have d12 : s1 ≠ s2 := h12.ne
    have d23 : s2 ≠ s3 := h23.ne
    rw [List.nodup_cons] at hnd
    rw [List.isChain_cons_cons] at hch
    obtain ⟨l, hl, hR, hH, ht⟩ := ladderTwice G Sq h01 h12 h23 h30 hd02 hd13 (h :: t) (by simp) hnd.2 hch.2
    have hyh : G.Adj y h := hch.1
    have hT : ∀ (P : List (Y × A)), (∀ w, w ∈ P ↔ w.1 = y ∧ (w.2 = s0 ∨ w.2 = s1 ∨ w.2 = s2 ∨ w.2 = s3)) →
        Disjoint {p : Y × A | p.1 ∈ h :: t ∧ (p.2 = s0 ∨ p.2 = s1 ∨ p.2 = s2 ∨ p.2 = s3)}
          {p | p ∈ P} := by
      intro P hP
      rw [Set.disjoint_left]
      rintro ⟨x, k⟩ h1 h2
      have hx : x = y := ((hP _).mp h2).1
      have hx1 : x ∈ h :: t := h1.1
      exact hnd.1 (hx ▸ hx1)
    have hset : ∀ (P : List (Y × A)), (∀ w, w ∈ P ↔ w.1 = y ∧ (w.2 = s0 ∨ w.2 = s1 ∨ w.2 = s2 ∨ w.2 = s3)) →
        {p : Y × A | p.1 ∈ h :: t ∧ (p.2 = s0 ∨ p.2 = s1 ∨ p.2 = s2 ∨ p.2 = s3)} ∪ {p | p ∈ P} =
          {p | p.1 ∈ y :: h :: t ∧ (p.2 = s0 ∨ p.2 = s1 ∨ p.2 = s2 ∨ p.2 = s3)} := by
      intro P hP
      ext ⟨x, k⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, hP, List.mem_cons]
      tauto
    rcases hH h (by simp) with hg | hg
    ·
      set P : List (Y × A) := [(y, s1), (y, s0), (y, s3), (y, s2)] with hPdef
      have hPm : ∀ w, w ∈ P ↔ w.1 = y ∧ (w.2 = s0 ∨ w.2 = s1 ∨ w.2 = s2 ∨ w.2 = s3) := by
        rintro ⟨x, k⟩
        simp only [hPdef, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        tauto
      have hP : IsPathOn (G □ Sq) {p | p ∈ P} P := by
        refine ⟨?_, fun w => Iff.rfl, ?_⟩
        · simp [hPdef, d01, d01.symm, d12, d12.symm, d23, d23.symm, d30, d30.symm, hd02, hd02.symm, hd13, hd13.symm]
        · simp [hPdef, boxProd_adj, h01.symm, h30.symm, h23.symm]
      obtain ⟨l', hl', hE, hkeep, hnew, ha, hb⟩ := insertBridges hl hg hP rfl rfl (hT P hPm)
        (by simp [boxProd_adj, hyh.symm]) (by simp [boxProd_adj, hyh])
      refine ⟨l', hset P hPm ▸ hl', ?_, ?_, ?_⟩
      · intro z hz
        rw [List.mem_cons] at hz
        rcases hz with hz | hz
        · rw [hz]
          have := hnew s((y, s1), (y, s0)) (by simp [hPdef, pE_cons_cons])
          rwa [Sym2.eq_swap] at this
        · refine hkeep _ (hR z hz) ?_
          intro he
          rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact d01 (congrArg Prod.snd h1)
          · exact hd02 (congrArg Prod.snd h1)
      · intro z hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        rw [← hz]
        right
        have := hnew s((y, s0), (y, s3)) (by simp [hPdef, pE_cons_cons])
        rwa [Sym2.eq_swap] at this

      · refine stepTwice d12 hnd.1 ht hE hkeep ha hb ?_
        intro k e
        simp [hPdef, horizontal_ne d01.symm, horizontal_ne d30.symm, horizontal_ne d23.symm]
    ·
      set P : List (Y × A) := [(y, s3), (y, s2), (y, s1), (y, s0)] with hPdef
      have hPm : ∀ w, w ∈ P ↔ w.1 = y ∧ (w.2 = s0 ∨ w.2 = s1 ∨ w.2 = s2 ∨ w.2 = s3) := by
        rintro ⟨x, k⟩
        simp only [hPdef, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        tauto
      have hP : IsPathOn (G □ Sq) {p | p ∈ P} P := by
        refine ⟨?_, fun w => Iff.rfl, ?_⟩
        · simp [hPdef, d01, d01.symm, d12, d12.symm, d23, d23.symm, d30, d30.symm, hd02, hd02.symm, hd13, hd13.symm]
        · simp [hPdef, boxProd_adj, h23.symm, h12.symm, h01.symm]
      obtain ⟨l', hl', hE, hkeep, hnew, ha, hb⟩ := insertBridges hl hg hP rfl rfl (hT P hPm)
        (by simp [boxProd_adj, hyh.symm]) (by simp [boxProd_adj, hyh])
      refine ⟨l', hset P hPm ▸ hl', ?_, ?_, ?_⟩
      · intro z hz
        rw [List.mem_cons] at hz
        rcases hz with hz | hz
        · rw [hz]
          have := hnew s((y, s1), (y, s0)) (by simp [hPdef, pE_cons_cons])
          rwa [Sym2.eq_swap] at this
        · refine hkeep _ (hR z hz) ?_
          intro he
          rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact d30 (congrArg Prod.snd h1).symm
          · exact hd13 (congrArg Prod.snd h2)
      · intro z hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        rw [← hz]
        left
        have := hnew s((y, s2), (y, s1)) (by simp [hPdef, pE_cons_cons])
        rwa [Sym2.eq_swap] at this
      · refine stepTwice d30 hnd.1 ht hE hkeep ha hb ?_
        intro k e
        simp [hPdef, horizontal_ne d23.symm, horizontal_ne d12.symm, horizontal_ne d01.symm]

variable {V I : Type*} [DecidableEq V] [DecidableEq I]
variable {X : SimpleGraph V} {Λ : SimpleGraph I} {U : Finset V} {pt : V → V}

theorem splice (c : I → PathCover X U pt) {I0 : Set I} {α β : I}
    (hneAB : α ≠ β) (hα : α ∈ I0) (hβ : β ∈ I0)
    {C0 : List (V × I)} (hC0 : IsCycOn (X □ Λ) {p | p.2 ∈ I0} C0)
    (hrung : ∀ u ∈ U, s((u, α), (u, β)) ∈ cE C0)
    {lp : List (I × I)} (hne : lp ≠ []) (hnd : (flat lp).Nodup)
    (hch : (flat lp).IsChain Λ.Adj)
    (hfirst : Λ.Adj α (lp.head hne).1) (hlast : Λ.Adj (lp.getLast hne).2 β)
    (hlayers : ∀ i, i ∈ flat lp ↔ i ∉ I0) :
    ∃ l, IsCycOn (X □ Λ) Set.univ l ∧
      (∀ k ∈ I0, ∀ e : Sym2 V, Sym2.map (·, k) e ∈ cE l ↔ Sym2.map (·, k) e ∈ cE C0) ∧
      (∀ k ∈ flat lp, ∀ e' : Sym2 V, Sym2.map (·, k) e' ∈ cE l ↔ e' ∈ (c k).edges) := by
  have key : ∀ U' : Finset V, U' ⊆ U → ∃ l,
      IsCycOn (X □ Λ) ({p | p.2 ∈ I0} ∪ {p | ∃ u ∈ U', p ∈ zig c u lp}) l ∧
      (∀ e ∈ cE l, e ∈ cE C0 ∨ ∃ u ∈ U', e = s((u, α), (u, (lp.head hne).1)) ∨
          e = s((u, (lp.getLast hne).2), (u, β)) ∨ e ∈ pE (zig c u lp)) ∧
      (∀ u ∈ U, u ∉ U' → s((u, α), (u, β)) ∈ cE l) ∧
      (∀ k : I, ∀ e : Sym2 V, Sym2.map (·, k) e ∈ cE C0 → Sym2.map (·, k) e ∈ cE l) ∧
      (∀ u ∈ U', ∀ e ∈ pE (zig c u lp), e ∈ cE l) := by
    intro U'
    induction U' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨C0, by simpa using hC0, fun e he => Or.inl he, fun u hu _ => hrung u hu, fun _ _ h => h, by simp⟩
    | insert u U' hu ih =>
      intro hsub
      have huU : u ∈ U := hsub (Finset.mem_insert_self u U')
      obtain ⟨l, hl, hE, hR, hK, hZ⟩ := ih ((Finset.subset_insert u U').trans hsub)
      obtain ⟨z1, z2, z3⟩ := zig_spec (c := c) huU lp hne hch
      have hP : IsPathOn (X □ Λ) {p | p ∈ zig c u lp} (zig c u lp) :=
        ⟨nodup_zig huU hnd, fun w => Iff.rfl, z1⟩
      have hdisj : Disjoint ({p : V × I | p.2 ∈ I0} ∪ {p | ∃ u' ∈ U', p ∈ zig c u' lp})
          {p | p ∈ zig c u lp} := by
        rw [Set.disjoint_left]
        rintro ⟨x, k⟩ h1 h2
        simp only [Set.mem_ofPred_eq, mem_zig] at h2
        rcases h1 with h1 | ⟨u', hu', h1⟩
        · exact (hlayers k).mp h2.1 h1
        · rw [mem_zig] at h1
          have hne' : u' ≠ u := fun h => hu (h ▸ hu')
          exact (c k).disj u' (hsub (Finset.mem_insert_of_mem hu')) u huU hne' x h1.2 h2.2
      have hap : (X □ Λ).Adj (u, α) (u, (lp.head hne).1) := by simp [boxProd_adj, hfirst]
      have hqb : (X □ Λ).Adj (u, (lp.getLast hne).2) (u, β) := by simp [boxProd_adj, hlast]
      obtain ⟨l', hl', hE', hkeep, hnew⟩ := insert_path hl (hR u huU hu) hP z2 z3 hdisj hap hqb
      refine ⟨l', ?_, ?_, ?_, ?_, ?_⟩
      · convert hl' using 1
        ext p
        simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert]
        constructor
        · rintro (h | ⟨u', rfl | hu', h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr ⟨u', hu', h⟩)
        · rintro ((h | ⟨u', hu', h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨u', Or.inr hu', h⟩
          · exact Or.inr ⟨u, Or.inl rfl, h⟩
      · intro e he
        rcases hE' e he with h | h | h | h
        · rcases hE e h with h' | ⟨u', hu', h'⟩
          · exact Or.inl h'
          · exact Or.inr ⟨u', Finset.mem_insert_of_mem hu', h'⟩
        · exact Or.inr ⟨u, Finset.mem_insert_self u U', Or.inl h⟩
        · exact Or.inr ⟨u, Finset.mem_insert_self u U', Or.inr (Or.inl h)⟩
        · exact Or.inr ⟨u, Finset.mem_insert_self u U', Or.inr (Or.inr h)⟩
      · intro u'' hu'' hnot
        rw [Finset.mem_insert, not_or] at hnot
        refine hkeep _ (hR u'' hu'' hnot.2) ?_
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hnot.1 (congrArg Prod.fst h1)
        · exact hnot.1 (congrArg Prod.fst h1)
      · exact fun k e h => hkeep _ (hK k e h) (horizontal_ne hneAB _ _ _ _)
      · intro u' hu' e he
        rw [Finset.mem_insert] at hu'
        rcases hu' with rfl | hu'
        · exact hnew e he
        · refine hkeep e (hZ u' hu' e he) ?_
          intro h
          subst h
          have hmem : ((u, α) : V × I) ∈ zig c u' lp := mem_of_mem_pE he (Sym2.mem_mk_left _ _)
          rw [mem_zig] at hmem
          exact (hlayers α).mp hmem.1 hα
  obtain ⟨l, hl, hE, -, hK, hZ⟩ := key U subset_rfl
  have huniv : ({p : V × I | p.2 ∈ I0} ∪ {p | ∃ u ∈ U, p ∈ zig c u lp}) = Set.univ := by
    ext ⟨x, k⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hk : k ∈ I0
    · exact Or.inl hk
    · obtain ⟨u, hu, hx⟩ := (c k).cover x
      exact Or.inr ⟨u, hu, mem_zig.mpr ⟨(hlayers k).mpr hk, hx⟩⟩
  refine ⟨l, huniv ▸ hl, ?_, fun k hk e' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · intro k hk e
    refine ⟨fun h => ?_, hK k e⟩
    rcases hE _ h with h | ⟨u, hu, h | h | h⟩
    · exact h
    · exact (horizontal_ne hfirst.ne _ _ _ _ h).elim
    · exact (horizontal_ne hlast.ne _ _ _ _ h).elim
    · obtain ⟨x, hx⟩ : ∃ x, x ∈ e := by
        induction e using Sym2.ind with
        | h x y => exact ⟨x, Sym2.mem_mk_left _ _⟩
      have hm : (x, k) ∈ zig c u lp := mem_of_mem_pE h (Sym2.mem_map.mpr ⟨x, hx, rfl⟩)
      exact ((hlayers k).mp (mem_zig.mp hm).1 hk).elim
  · have hk0 : k ∉ I0 := (hlayers k).mp hk
    obtain ⟨a0, ha0⟩ : ∃ a, a ∈ e' := by
      induction e' using Sym2.ind with
      | h a b => exact ⟨a, Sym2.mem_mk_left a b⟩
    have hpt : ((a0, k) : V × I) ∈ Sym2.map (·, k) e' := Sym2.mem_map.mpr ⟨a0, ha0, rfl⟩
    rcases hE _ h with h' | ⟨u, hu, h' | h' | h'⟩
    · have h1 : ((a0, k) : V × I) ∈ C0 ++ C0.take 1 := mem_of_mem_pE h' hpt
      rw [List.mem_append] at h1
      have h2 : ((a0, k) : V × I) ∈ C0 := h1.elim id (fun h => List.mem_of_mem_take h)
      exact (hk0 ((hC0.mem _).mp h2)).elim
    · have h1 : ((u, α) : V × I) ∈ Sym2.map (·, k) e' := h' ▸ Sym2.mem_mk_left _ _
      have h2 : α = k := layer_of_mem_map h1
      exact (hk0 (h2 ▸ hα)).elim
    · have h1 : ((u, β) : V × I) ∈ Sym2.map (·, k) e' := h' ▸ Sym2.mem_mk_right _ _
      have h2 : β = k := layer_of_mem_map h1
      exact (hk0 (h2 ▸ hβ)).elim
    · rcases mem_pE_zig (c := c) hu lp hch _ h' with ⟨k', hk', e'', he'', heq⟩ |
        ⟨x, i, j, hij, heq⟩
      · obtain ⟨rfl, rfl⟩ := map_layer_inj heq
        exact Finset.mem_biUnion.mpr ⟨u, hu, List.mem_toFinset.mpr he''⟩
      · have h1 : ((x, i) : V × I) ∈ Sym2.map (·, k) e' := heq ▸ Sym2.mem_mk_left _ _
        have h2 : ((x, j) : V × I) ∈ Sym2.map (·, k) e' := heq ▸ Sym2.mem_mk_right _ _
        have hi : i = k := layer_of_mem_map h1
        have hj : j = k := layer_of_mem_map h2
        subst hi hj
        exact absurd hij (Λ.irrefl)
  · obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.mp h
    exact hZ u hu _ (pE_zig_of_mem lp k hk e' (List.mem_toFinset.mp he))

variable {Yt : Type*} [DecidableEq Yt]

theorem assemble (X : SimpleGraph V) (Ygr : SimpleGraph Yt)
    {U : Finset V} {pt : V → V}
    (c : Yt × Fin 4 → PathCover X U pt)
    (tX : List V) (htX : tX ≠ []) (htXnd : tX.Nodup) (htXch : tX.IsChain X.Adj)
    (htXcov : ∀ x, x ∈ tX)
    (y0 : Yt) (ty : List Yt) (hty : ty ≠ []) (hYnd : (y0 :: ty).Nodup)
    (hYch : (y0 :: ty).IsChain Ygr.Adj) (hYcov : ∀ y, y ∈ y0 :: ty) :
    ∃ l, IsCycOn (X □ (Ygr □ cycleGraph 4)) Set.univ l ∧
      (∀ k : Yt × Fin 4, k.1 ≠ y0 → ∀ e : Sym2 V,
        Sym2.map (·, k) e ∈ cE l ↔ e ∈ (c k).edges) ∧
      (∀ e : Sym2 V, ∃ a b : Fin 4, a ≠ b ∧ ∀ k : Fin 4,
        Sym2.map (·, (y0, k)) e ∈ cE l ↔ e ∈ pE tX ∧ (k = a ∨ k = b)) := by
  classical
  set Λ := Ygr □ cycleGraph 4 with hΛ

  have hΛ01 : Λ.Adj (y0, 0) (y0, 1) := by simp [hΛ, boxProd_adj, C4_01]
  have hΛ12 : Λ.Adj (y0, 1) (y0, 2) := by simp [hΛ, boxProd_adj, C4_12]
  have hΛ23 : Λ.Adj (y0, 2) (y0, 3) := by simp [hΛ, boxProd_adj, C4_23]
  have hΛ30 : Λ.Adj (y0, 3) (y0, 0) := by simp [hΛ, boxProd_adj, C4_30]
  obtain ⟨C0, hC0, hrung0, -, ht⟩ := ladderTwice X Λ hΛ01 hΛ12 hΛ23 hΛ30 (by simp) (by simp)
    tX htX htXnd htXch
  set I0 : Set (Yt × Fin 4) := {i | i.1 = y0} with hI0
  have hC0' : IsCycOn (X □ Λ) {p | p.2 ∈ I0} C0 := by
    convert hC0 using 1
    ext ⟨x, y, k⟩
    simp only [hI0, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro rfl
      refine ⟨htXcov x, ?_⟩
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp
    · rintro ⟨-, h | h | h | h⟩ <;> exact h.1

  rw [List.nodup_cons] at hYnd
  rw [List.isChain_cons] at hYch
  obtain ⟨y1, ty', rfl⟩ := List.exists_cons_of_ne_nil hty
  have hy01 : Ygr.Adj y0 y1 := hYch.1 y1 (by simp)
  obtain ⟨C1, hC1, hrung1, -⟩ := ladder Ygr (cycleGraph 4) C4_01 C4_12 C4_23 C4_30
    (by decide) (by decide) (y1 :: ty') (by simp) hYnd.2 hYch.2
  obtain ⟨m, r, hm, -, hform⟩ := exists_rotation hC1 (hrung1 y1 (by simp))

  have hmnd : m.Nodup := hm.nodup
  have hmch : m.IsChain Λ.Adj := hm.chain.left_of_append
  have hmmem : ∀ i : Yt × Fin 4, i ∈ m ↔ i.1 ∈ y1 :: ty' := by
    rintro ⟨y, k⟩
    rw [hm.mem]
    simp only [Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, fin4_cases k⟩
  have hmlen : m.length = 4 * (y1 :: ty').length := by
    rw [← List.toFinset_card_of_nodup hmnd]
    have : m.toFinset = (y1 :: ty').toFinset ×ˢ (Finset.univ : Finset (Fin 4)) := by
      ext ⟨y, k⟩
      simp [hmmem]
    rw [this, Finset.card_product, List.toFinset_card_of_nodup hYnd.2, Finset.card_univ,
      Fintype.card_fin, mul_comm]
  have heven : Even m.length := by rw [hmlen]; exact even_two_mul 2 |>.mul_right _
  set lp := pairUp m with hlp
  have hflat : flat lp = m := flat_pairUp m heven
  have hne : lp ≠ [] := by
    intro h
    have : m = [] := by rw [← hflat, h]; rfl
    rw [this] at hmlen
    simp at hmlen
  have hlayers : ∀ i, i ∈ flat lp ↔ i ∉ I0 := by
    rintro ⟨y, k⟩
    rw [hflat, hmmem]
    simp only [hI0, Set.mem_ofPred_eq]
    constructor
    · rintro h rfl; exact hYnd.1 h
    · intro h
      rcases List.mem_cons.mp (hYcov y) with h' | h'
      · exact absurd h' h
      · exact h'
  have hhead := flat_head lp hne
  have hlast := flat_getLast lp hne
  rw [hflat] at hhead hlast
  have finish : ∀ {α β : Yt × Fin 4}, α ≠ β → α ∈ I0 → β ∈ I0 →
      (∀ u ∈ U, s((u, α), (u, β)) ∈ cE C0) →
      Λ.Adj α (lp.head hne).1 → Λ.Adj (lp.getLast hne).2 β →
      ∃ l, IsCycOn (X □ Λ) Set.univ l ∧
        (∀ k : Yt × Fin 4, k.1 ≠ y0 → ∀ e : Sym2 V,
          Sym2.map (·, k) e ∈ cE l ↔ e ∈ (c k).edges) ∧
        (∀ e : Sym2 V, ∃ a b : Fin 4, a ≠ b ∧ ∀ k : Fin 4,
          Sym2.map (·, (y0, k)) e ∈ cE l ↔ e ∈ pE tX ∧ (k = a ∨ k = b)) := by
    intro α β hneAB hα hβ hr hf hl
    obtain ⟨l, hc, h0, h1⟩ := splice c hneAB hα hβ hC0' hr hne
      (hflat ▸ hmnd) (hflat ▸ hmch) hf hl hlayers
    refine ⟨l, hc, fun k hk => h1 k ((hlayers k).mpr hk), ?_⟩
    intro e
    obtain ⟨⟨i, a⟩, ⟨j, b⟩, hd, he⟩ := ht e
    by_cases hm : e ∈ pE tX
    · have ly : ∀ u : Yt × Fin 4, Sym2.map (·, u) e ∈ cE C0 → u.1 = y0 := by
        intro u hu
        obtain ⟨x, hx⟩ : ∃ x, x ∈ e := by
          induction e using Sym2.ind with
          | h x y => exact ⟨x, Sym2.mem_mk_left _ _⟩
        have hp : (x, u) ∈ C0 ++ C0.take 1 := mem_of_mem_pE hu (Sym2.mem_map.mpr ⟨x,hx,rfl⟩)
        exact (hC0'.mem _).mp ((List.mem_append.mp hp).elim id (fun h => List.mem_of_mem_take h))
      have hi : i = y0 := ly (i,a) ((he _).mpr ⟨hm, Or.inl rfl⟩)
      have hj : j = y0 := ly (j,b) ((he _).mpr ⟨hm, Or.inr rfl⟩)
      subst i j
      refine ⟨a, b, fun h => hd (by rw [h]), fun k => ?_⟩
      rw [h0 _ (show (y0,k) ∈ I0 from rfl), he]
      simp
    · refine ⟨0, 1, by decide, fun k => ?_⟩
      rw [h0 _ (show (y0,k) ∈ I0 from rfl), he]
      simp [hm]
  rcases hform with rfl | rfl
  ·
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.some.injEq] at hlast
    refine finish (α := (y0, 1)) (β := (y0, 0)) (by simp) rfl rfl (fun u _ => ?_) ?_ ?_
    · rw [Sym2.eq_swap]; exact hrung0 u (htXcov u)
    · rw [← hhead]; simp [hΛ, boxProd_adj, hy01]
    · rw [← hlast]; simp [hΛ, boxProd_adj, hy01.symm]
  ·
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.some.injEq] at hlast
    refine finish (α := (y0, 0)) (β := (y0, 1)) (by simp) rfl rfl (fun u _ => hrung0 u (htXcov u)) ?_ ?_
    · rw [← hhead]; simp [hΛ, boxProd_adj, hy01]
    · rw [← hlast]; simp [hΛ, boxProd_adj, hy01.symm]

open Gray3

abbrev Bits (b : ℕ) := Fin b → Bool

noncomputable def squareFirst (b : ℕ) : Q b □ cycleGraph 4 ≃g Q 2 □ Q b where
  toEquiv := (Equiv.prodComm _ _).trans (c4Iso.toEquiv.prodCongr (Equiv.refl _))
  map_rel_iff' := by
    rintro ⟨x, i⟩ ⟨y, j⟩
    change (Q 2).Adj (c4Iso i) (c4Iso j) ∧ x = y ∨
      (Q b).Adj x y ∧ c4Iso i = c4Iso j ↔
      (Q b).Adj x y ∧ i = j ∨ (cycleGraph 4).Adj i j ∧ x = y
    rw [c4Iso.map_adj_iff, c4Iso.injective.eq_iff, or_comm]

variable {J : Type*} [DecidableEq J] {Λ' : SimpleGraph J}

lemma moveLayers (φ : Λ ≃g Λ') {l : List (V × I)}
    (hl : IsCycOn (X □ Λ) Set.univ l) :
    ∃ E ∈ hamCycleSet (X □ Λ'), ∀ k : I, ∀ e : Sym2 V,
      Sym2.map (·, φ k) e ∈ E ↔ Sym2.map (·, k) e ∈ cE l := by
  let ψ := boxIso (RelIso.refl X.Adj) φ
  refine ⟨(cE (l.map ψ)).toFinset, ⟨_, ⟨hl.nodup.map ψ.injective, fun w => ?_,
    ?_, by simpa using hl.len⟩, rfl⟩, ?_⟩
  · simp only [Set.mem_univ, iff_true, List.mem_map]
    exact ⟨ψ.symm w, (hl.mem _).2 trivial, ψ.apply_symm_apply w⟩
  · rw [← List.map_take, ← List.map_append, List.isChain_map]
    exact hl.chain.imp fun _ _ h => ψ.map_adj_iff.2 h
  · intro k e
    have hh : Sym2.map (·, φ k) e = Sym2.map ψ (Sym2.map (·, k) e) := by
      induction e using Sym2.ind with
      | h a b => rfl
    rw [List.mem_toFinset, cE, ← List.map_take, ← List.map_append, pE_map, ← cE, hh,
      List.mem_map]
    exact ⟨fun ⟨_, hm, he⟩ => Sym2.map.injective ψ.injective he ▸ hm, fun hm => ⟨_, hm, rfl⟩⟩

variable {b : ℕ}

abbrev Layers (y₀ : Bits b) := Bits 2 × {y : Bits b // y ≠ y₀}

lemma layersCard (y₀ : Bits b) : Fintype.card (Layers y₀) = 4 * (2 ^ b - 1) := by
  rw [Fintype.card_prod, Fintype.card_subtype_compl (fun y => y = y₀)]
  simp [Bits]

abbrev EdgeSet (V : Type*) (b : ℕ) := Finset (Sym2 (V × Bits 2 × Bits b))

def Reads (t : List V) (y₀ : Bits b) (c : Layers y₀ → PathCover X U pt)
    (E : EdgeSet V b) : Prop :=
  (∀ k : Layers y₀, ∀ e : Sym2 V,
    Sym2.map (·, (k.1, k.2.val)) e ∈ E ↔ e ∈ (c k).edges) ∧
  (∀ e : Sym2 V, ∃ i j : Bits 2, i ≠ j ∧ ∀ k : Bits 2,
    Sym2.map (·, (k, y₀)) e ∈ E ↔ e ∈ pE t ∧ (k = i ∨ k = j))

theorem foldChoices (hb : 1 ≤ b) (X : SimpleGraph V) {U : Finset V} {pt : V → V}
    (t : List V) (ht : t ≠ []) (hnd : t.Nodup) (hch : t.IsChain X.Adj) (hcov : ∀ x, x ∈ t) :
    ∃ y₀ : Bits b, ∀ c : Layers y₀ → PathCover X U pt,
      ∃ E ∈ hamCycleSet (X □ (Q 2 □ Q b)), Reads t y₀ c E := by
  obtain ⟨y₀, ty, hty, hynd, hych, hycov⟩ := Q_hamPath' b hb
  obtain ⟨y₁, ys, rfl⟩ := List.exists_cons_of_ne_nil hty
  have hd : y₁ ≠ y₀ := fun h => (List.nodup_cons.mp hynd).1 (by simp [h])
  refine ⟨y₀, fun c => ?_⟩
  let d : Bits b × Fin 4 → PathCover X U pt := fun k =>
    if h : k.1 ≠ y₀ then c (c4Iso k.2, ⟨k.1,h⟩) else c (c4Iso 0, ⟨y₁,hd⟩)
  obtain ⟨l, hl, hfree, hbase⟩ := assemble X (Q b) d t ht hnd hch hcov y₀ _
    hty hynd hych hycov
  obtain ⟨E, hE, hread⟩ := moveLayers (squareFirst b) hl
  change ∀ k : Bits b × Fin 4, ∀ e : Sym2 V,
    Sym2.map (·, (c4Iso k.2, k.1)) e ∈ E ↔ Sym2.map (·, k) e ∈ cE l at hread
  refine ⟨E, hE, ?_, ?_⟩
  · rintro ⟨i,y,hy⟩ e
    obtain ⟨k,rfl⟩ := c4Iso.surjective i
    exact (hread (y,k) e).trans ((hfree (y,k) hy e).trans (by simp [d,hy]))
  · intro e
    obtain ⟨i,j,hij,he⟩ := hbase e
    refine ⟨c4Iso i, c4Iso j, c4Iso.injective.ne hij, fun k => ?_⟩
    obtain ⟨a,rfl⟩ := c4Iso.surjective k
    exact (hread (y₀,a) e).trans ((he a).trans (by simp only [c4Iso.injective.eq_iff]))

theorem fold [Fintype V] (hb : 1 ≤ b) (X : SimpleGraph V) {U : Finset V} {pt : V → V}
    (A : Finset (PathCover X U pt)) (hA : Set.InjOn PathCover.edges (A : Set (PathCover X U pt)))
    (t : List V) (ht : t ≠ []) (hnd : t.Nodup) (hch : t.IsChain X.Adj) (hcov : ∀ x, x ∈ t) :
    ∃ (y₀ : Bits b) (Φ : (Layers y₀ → A) → EdgeSet V b),
      Function.Injective Φ ∧
      (∀ f, Φ f ∈ hamCycleSet (X □ (Q 2 □ Q b)) ∧ Reads t y₀ (fun k => (f k).val) (Φ f)) ∧
      (Set.range Φ).ncard = A.card ^ (4 * (2 ^ b - 1)) ∧
      A.card ^ (4 * (2 ^ b - 1)) ≤ (hamCycleSet (X □ (Q 2 □ Q b))).ncard := by
  classical
  obtain ⟨y₀,h⟩ := foldChoices (U := U) (pt := pt) hb X t ht hnd hch hcov
  choose Φ hmem hr using fun f : Layers y₀ → A => h (fun k => (f k).val)
  have hi : Function.Injective Φ := by
    intro f g hfg
    funext k
    apply Subtype.ext
    apply hA (f k).property (g k).property
    ext e
    rw [← (hr f).1 k e, ← (hr g).1 k e, hfg]
  have hc : (Set.range Φ).ncard = A.card ^ (4 * (2 ^ b - 1)) := by
    rw [Set.ncard_range_of_injective hi, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_coe, layersCard]
  refine ⟨y₀, Φ, hi, fun f => ⟨hmem f, hr f⟩, hc, ?_⟩
  rw [← hc]
  apply Set.ncard_le_ncard
  · rintro _ ⟨f,rfl⟩
    exact hmem f
  · exact Set.toFinite _

end GrayFold
