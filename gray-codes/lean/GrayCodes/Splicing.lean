module

public import GrayCodes.CycleLists

@[expose] public section

/-!
# The splicing lemma

Abstract version. `X` is the graph of the layers, `Λ` the graph of the indices of the layers. The total graph is the Cartesian
product `X □ Λ`.

We are given:
* a family `A` of covers of `X` by paths, all with the same pairs of ends `u ↦ pt u` (`u ∈ U`);
* a cycle `C0` visiting exactly the layers with index in `I0`, and containing for every `u ∈ U` the edge `(u, α) – (u, β)`;
* an even sequence of layers `λ₁, …, λ_L` (given as a list of pairs), visiting once every layer outside `I0`, with `α ~ λ₁` and
  `λ_L ~ β` in `Λ`.

Then `X □ Λ` has at least `|A|^L` Hamiltonian cycles.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CycleLists

variable {W : Type*}

lemma mem_pE_append {A B : List W} {e : Sym2 W} :
    e ∈ pE (A ++ B) ↔
      e ∈ pE A ∨ e ∈ pE B ∨ ∃ x ∈ A.getLast?, ∃ y ∈ B.head?, e = s(x, y) := by
  cases B with
  | nil => simp
  | cons b B =>
    rw [pE_append_cons]
    induction A using List.reverseRecOn with
    | nil => simp
    | append_singleton A a _ =>
      rw [List.append_assoc, List.singleton_append, pE_append_cons A a [b]]
      simp only [pE_cons_cons, pE_single, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.getLast?_append, List.getLast?_singleton, Option.mem_def,
        List.head?_cons, Option.some.injEq, exists_eq_left]
      simp
      tauto

end CycleLists

namespace Splicing

open CycleLists SimpleGraph

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- A cover of `X` by paths: for every `u ∈ U`, a path from `u` to `pt u`. The paths are disjoint and cover all vertices. -/
structure PathCover (X : SimpleGraph V) (U : Finset V) (pt : V → V) where
  path : V → List V
  nodup : ∀ u ∈ U, (path u).Nodup
  chain : ∀ u ∈ U, (path u).IsChain X.Adj
  head : ∀ u ∈ U, (path u).head? = some u
  last : ∀ u ∈ U, (path u).getLast? = some (pt u)
  disj : ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → ∀ x, x ∈ path u → x ∉ path u'
  cover : ∀ x, ∃ u ∈ U, x ∈ path u

variable {X : SimpleGraph V} {Λ : SimpleGraph I} {U : Finset V} {pt : V → V}

/-- The set of edges of a cover: it identifies the cover. -/
def PathCover.edges (c : PathCover X U pt) : Finset (Sym2 V) :=
  U.biUnion fun u => (pE (c.path u)).toFinset

/-- The sequence of the layers, flattened. -/
def flat (lp : List (I × I)) : List I := lp.flatMap fun q => [q.1, q.2]

@[simp] lemma flat_nil : flat ([] : List (I × I)) = [] := rfl
@[simp] lemma flat_cons (q : I × I) (lp : List (I × I)) :
    flat (q :: lp) = q.1 :: q.2 :: flat lp := rfl

/-- A round trip: the path of `u` in the layer `q.1`, then the same route backwards in the layer `q.2`. -/
def block (c : I → PathCover X U pt) (u : V) (q : I × I) : List (V × I) :=
  (c q.1).path u |>.map (·, q.1) |>.append ((c q.2).path u |>.reverse |>.map (·, q.2))

/-- The zigzag of `u` through all the layers. -/
def zig (c : I → PathCover X U pt) (u : V) (lp : List (I × I)) : List (V × I) :=
  lp.flatMap (block c u)

@[simp] lemma zig_nil (c : I → PathCover X U pt) (u : V) : zig c u [] = [] := rfl
@[simp] lemma zig_cons (c : I → PathCover X U pt) (u : V) (q : I × I) (lp : List (I × I)) :
    zig c u (q :: lp) = block c u q ++ zig c u lp := rfl

lemma mem_block {c : I → PathCover X U pt} {u : V} {q : I × I} {x : V} {k : I} :
    (x, k) ∈ block c u q ↔ (k = q.1 ∧ x ∈ (c q.1).path u) ∨ (k = q.2 ∧ x ∈ (c q.2).path u) := by
  unfold block
  simp only [List.append_eq, List.mem_append, List.mem_map, List.mem_reverse, Prod.mk.injEq]
  constructor
  · rintro (⟨y, hy, rfl, rfl⟩ | ⟨y, hy, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hy⟩
    · exact Or.inr ⟨rfl, hy⟩
  · rintro (⟨rfl, hy⟩ | ⟨rfl, hy⟩)
    · exact Or.inl ⟨x, hy, rfl, rfl⟩
    · exact Or.inr ⟨x, hy, rfl, rfl⟩

lemma mem_zig {c : I → PathCover X U pt} {u : V} {lp : List (I × I)} {x : V} {k : I} :
    (x, k) ∈ zig c u lp ↔ k ∈ flat lp ∧ x ∈ (c k).path u := by
  induction lp with
  | nil => simp
  | cons q lp ih =>
    rw [zig_cons, List.mem_append, mem_block, ih, flat_cons]
    simp only [List.mem_cons]
    constructor
    · rintro ((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, h⟩
      · exact ⟨Or.inr (Or.inl rfl), h⟩
      · exact ⟨Or.inr (Or.inr h1), h2⟩
    · rintro ⟨rfl | rfl | h1, h2⟩
      · exact Or.inl (Or.inl ⟨rfl, h2⟩)
      · exact Or.inl (Or.inr ⟨rfl, h2⟩)
      · exact Or.inr ⟨h1, h2⟩

lemma nodup_zig {c : I → PathCover X U pt} {u : V} (hu : u ∈ U) {lp : List (I × I)}
    (hnd : (flat lp).Nodup) : (zig c u lp).Nodup := by
  induction lp with
  | nil => simp
  | cons q lp ih =>
    rw [flat_cons, List.nodup_cons, List.nodup_cons, List.mem_cons] at hnd
    obtain ⟨hq1, hq2, hnd⟩ := hnd
    rw [zig_cons, List.nodup_append]
    refine ⟨?_, ih hnd, ?_⟩
    · unfold block
      rw [List.append_eq, List.nodup_append]
      refine ⟨((c q.1).nodup u hu).map (fun a b h => by simpa using h),
        (List.nodup_reverse.mpr ((c q.2).nodup u hu)).map (fun a b h => by simpa using h), ?_⟩
      intro a ha b hb hab
      subst hab
      simp only [List.mem_map] at ha hb
      obtain ⟨y, -, rfl⟩ := ha
      obtain ⟨z, -, hz⟩ := hb
      simp only [Prod.mk.injEq] at hz
      exact hq1 (Or.inl hz.2.symm)
    · rintro ⟨x, k⟩ hb ⟨x', k'⟩ hz hxk
      simp only [Prod.mk.injEq] at hxk
      obtain ⟨rfl, rfl⟩ := hxk
      rw [mem_block] at hb
      rw [mem_zig] at hz
      rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hq1 (Or.inr hz.1)
      · exact hq2 hz.1

lemma block_spec {c : I → PathCover X U pt} {u : V} (hu : u ∈ U) {q : I × I}
    (hq : Λ.Adj q.1 q.2) :
    (block c u q).IsChain (X □ Λ).Adj ∧ (block c u q).head? = some (u, q.1) ∧
      (block c u q).getLast? = some (u, q.2) := by
  have h1 := (c q.1).head u hu
  have h1' := (c q.1).last u hu
  have h2 := (c q.2).head u hu
  have h2' := (c q.2).last u hu
  refine ⟨?_, ?_, ?_⟩
  · unfold block
    rw [List.append_eq, List.isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_map]
      exact ((c q.1).chain u hu).imp fun a b h => by simp [boxProd_adj, h]
    · rw [List.isChain_map, List.isChain_reverse]
      exact ((c q.2).chain u hu).imp fun a b h => by simp [boxProd_adj, h.symm]
    · intro x hx y hy
      rw [List.getLast?_map, h1'] at hx
      rw [List.head?_map, List.head?_reverse, h2'] at hy
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      simp [boxProd_adj, hq]
  · unfold block
    rw [List.append_eq, List.head?_append, List.head?_map, h1]
    rfl
  · unfold block
    rw [List.append_eq, List.getLast?_append, List.getLast?_map, List.getLast?_reverse, h2]
    rfl

lemma zig_spec {c : I → PathCover X U pt} {u : V} (hu : u ∈ U) :
    ∀ (lp : List (I × I)) (hne : lp ≠ []), (flat lp).IsChain Λ.Adj →
      (zig c u lp).IsChain (X □ Λ).Adj ∧ (zig c u lp).head? = some (u, (lp.head hne).1) ∧
        (zig c u lp).getLast? = some (u, (lp.getLast hne).2)
  | [], hne, _ => absurd rfl hne
  | [q], _, hch => by
    rw [flat_cons, flat_nil, List.isChain_cons_cons] at hch
    simpa using block_spec (c := c) hu hch.1
  | q :: q' :: lp, _, hch => by
    rw [flat_cons, List.isChain_cons_cons, List.isChain_cons] at hch
    obtain ⟨hq, hq', hch'⟩ := hch
    obtain ⟨b1, b2, b3⟩ := block_spec (c := c) hu hq
    obtain ⟨z1, z2, z3⟩ := zig_spec hu (q' :: lp) (by simp) hch'
    refine ⟨?_, ?_, ?_⟩
    · rw [zig_cons, List.isChain_append]
      refine ⟨b1, z1, fun x hx y hy => ?_⟩
      rw [b3] at hx; rw [z2] at hy
      simp only [Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      have : Λ.Adj q.2 q'.1 := hq' q'.1 (by simp)
      simp [boxProd_adj, this]
    · rw [zig_cons, List.head?_append, b2]; rfl
    · rw [zig_cons, List.getLast?_append, z3]; simp

/-- The edges of the zigzag are either edges of a path inside a layer, or "vertical" edges between two neighboring layers. -/
lemma mem_pE_zig {c : I → PathCover X U pt} {u : V} (hu : u ∈ U) :
    ∀ (lp : List (I × I)), (flat lp).IsChain Λ.Adj → ∀ e ∈ pE (zig c u lp),
      (∃ k ∈ flat lp, ∃ e' ∈ pE ((c k).path u), e = Sym2.map (·, k) e') ∨
        (∃ x i j, Λ.Adj i j ∧ e = s((x, i), (x, j)))
  | [], _, e, he => by simp at he
  | q :: lp, hch, e, he => by
    have hch' := hch
    rw [flat_cons, List.isChain_cons_cons] at hch'
    obtain ⟨hq, hrest⟩ := hch'
    have hrest' : (flat lp).IsChain Λ.Adj := hrest.tail
    rw [zig_cons, mem_pE_append] at he
    rcases he with he | he | ⟨x, hx, y, hy, rfl⟩
    · unfold block at he
      rw [List.append_eq, mem_pE_append] at he
      rcases he with he | he | ⟨x, hx, y, hy, rfl⟩
      · rw [pE_map, List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        exact Or.inl ⟨q.1, by simp, e', he', rfl⟩
      · rw [pE_map, pE_reverse, List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        exact Or.inl ⟨q.2, by simp, e', List.mem_reverse.mp he', rfl⟩
      · rw [List.getLast?_map, (c q.1).last u hu] at hx
        rw [List.head?_map, List.head?_reverse, (c q.2).last u hu] at hy
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        exact Or.inr ⟨pt u, q.1, q.2, hq, rfl⟩
    · rcases mem_pE_zig hu lp hrest' e he with ⟨k, hk, e', he', rfl⟩ | h
      · exact Or.inl ⟨k, by simp [hk], e', he', rfl⟩
      · exact Or.inr h
    · cases lp with
      | nil => simp at hy
      | cons q' lp =>
        rw [(block_spec (c := c) hu hq).2.2] at hx
        rw [(zig_spec (c := c) hu (q' :: lp) (by simp) hrest').2.1] at hy
        simp only [Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        rw [flat_cons, List.isChain_cons_cons] at hrest
        exact Or.inr ⟨u, q.2, q'.1, hrest.1, rfl⟩

/-- Conversely, every edge of a path of a layer appears in the zigzag. -/
lemma pE_zig_of_mem {c : I → PathCover X U pt} {u : V} :
    ∀ (lp : List (I × I)) (k : I), k ∈ flat lp → ∀ e' ∈ pE ((c k).path u),
      Sym2.map (·, k) e' ∈ pE (zig c u lp)
  | [], k, hk, _, _ => by simp at hk
  | q :: lp, k, hk, e', he' => by
    rw [zig_cons, mem_pE_append]
    rw [flat_cons, List.mem_cons, List.mem_cons] at hk
    rcases hk with rfl | rfl | hk
    · left; unfold block; rw [List.append_eq, mem_pE_append]
      left; rw [pE_map]; exact List.mem_map_of_mem he'
    · left; unfold block; rw [List.append_eq, mem_pE_append]
      right; left; rw [pE_map, pE_reverse]; exact List.mem_map_of_mem (List.mem_reverse.mpr he')
    · right; left; exact pE_zig_of_mem lp k hk e' he'

lemma map_layer_inj {k k' : I} {e e' : Sym2 V}
    (h : Sym2.map (·, k) e = Sym2.map (·, k') e') : k = k' ∧ e = e' := by
  induction e using Sym2.ind with
  | h a b =>
    induction e' using Sym2.ind with
    | h c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl, -⟩ | ⟨⟨rfl, rfl⟩, rfl, -⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, Sym2.eq_swap⟩

lemma layer_of_mem_map {k : I} {e : Sym2 V} {p : V × I} (hp : p ∈ Sym2.map (·, k) e) :
    p.2 = k := by
  rw [Sym2.mem_map] at hp
  obtain ⟨a, -, rfl⟩ := hp
  rfl

/-- **Construction of the cycle.** For an assignment `c` of covers to the layers, we get a Hamiltonian cycle of `X □ Λ` whose
horizontal edges in each layer `k` of the sequence are exactly those of `c k`. -/
theorem exists_cycle (c : I → PathCover X U pt) {I0 : Set I} {α β : I}
    (hα : α ∈ I0) (hβ : β ∈ I0)
    {C0 : List (V × I)} (hC0 : IsCycOn (X □ Λ) {p | p.2 ∈ I0} C0)
    (hrung : ∀ u ∈ U, s((u, α), (u, β)) ∈ cE C0)
    {lp : List (I × I)} (hne : lp ≠ []) (hnd : (flat lp).Nodup)
    (hch : (flat lp).IsChain Λ.Adj)
    (hfirst : Λ.Adj α (lp.head hne).1) (hlast : Λ.Adj (lp.getLast hne).2 β)
    (hlayers : ∀ i, i ∈ flat lp ↔ i ∉ I0) :
    ∃ l, IsCycOn (X □ Λ) Set.univ l ∧
      ∀ k ∈ flat lp, ∀ e' : Sym2 V, Sym2.map (·, k) e' ∈ cE l ↔ e' ∈ (c k).edges := by
  have key : ∀ U' : Finset V, U' ⊆ U → ∃ l,
      IsCycOn (X □ Λ) ({p | p.2 ∈ I0} ∪ {p | ∃ u ∈ U', p ∈ zig c u lp}) l ∧
      (∀ e ∈ cE l, e ∈ cE C0 ∨ ∃ u ∈ U', e = s((u, α), (u, (lp.head hne).1)) ∨
          e = s((u, (lp.getLast hne).2), (u, β)) ∨ e ∈ pE (zig c u lp)) ∧
      (∀ u ∈ U, u ∉ U' → s((u, α), (u, β)) ∈ cE l) ∧
      (∀ u ∈ U', ∀ e ∈ pE (zig c u lp), e ∈ cE l) := by
    intro U'
    induction U' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨C0, by simpa using hC0, fun e he => Or.inl he, fun u hu _ => hrung u hu, by simp⟩
    | insert u U' hu ih =>
      intro hsub
      have huU : u ∈ U := hsub (Finset.mem_insert_self u U')
      obtain ⟨l, hl, hE, hR, hZ⟩ := ih ((Finset.subset_insert u U').trans hsub)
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
      refine ⟨l', ?_, ?_, ?_, ?_⟩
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
  obtain ⟨l, hl, hE, -, hZ⟩ := key U subset_rfl
  have huniv : ({p : V × I | p.2 ∈ I0} ∪ {p | ∃ u ∈ U, p ∈ zig c u lp}) = Set.univ := by
    ext ⟨x, k⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hk : k ∈ I0
    · exact Or.inl hk
    · obtain ⟨u, hu, hx⟩ := (c k).cover x
      exact Or.inr ⟨u, hu, mem_zig.mpr ⟨(hlayers k).mpr hk, hx⟩⟩
  refine ⟨l, huniv ▸ hl, fun k hk e' => ⟨fun h => ?_, fun h => ?_⟩⟩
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

/-- The edge sets of the Hamiltonian cycles of `G` (unoriented cycles). -/
def hamCycleSet {W : Type*} [DecidableEq W] (G : SimpleGraph W) : Set (Finset (Sym2 W)) :=
  {E | ∃ l, IsCycOn G Set.univ l ∧ (cE l).toFinset = E}

/-- **Splicing lemma, abstract form.** -/
theorem splicing_card [Fintype V] [Fintype I]
    (A : Finset (PathCover X U pt)) (hA : Set.InjOn PathCover.edges (A : Set (PathCover X U pt)))
    {I0 : Set I} {α β : I} (hα : α ∈ I0) (hβ : β ∈ I0)
    {C0 : List (V × I)} (hC0 : IsCycOn (X □ Λ) {p | p.2 ∈ I0} C0)
    (hrung : ∀ u ∈ U, s((u, α), (u, β)) ∈ cE C0)
    {lp : List (I × I)} (hne : lp ≠ []) (hnd : (flat lp).Nodup)
    (hch : (flat lp).IsChain Λ.Adj)
    (hfirst : Λ.Adj α (lp.head hne).1) (hlast : Λ.Adj (lp.getLast hne).2 β)
    (hlayers : ∀ i, i ∈ flat lp ↔ i ∉ I0) :
    A.card ^ (flat lp).length ≤ (hamCycleSet (X □ Λ)).ncard := by
  classical
  have hlen : 0 < (flat lp).length := by
    obtain ⟨q, lp', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp
  rcases A.eq_empty_or_nonempty with hA0 | ⟨c₀, -⟩
  · subst hA0
    simp [Nat.zero_pow hlen]
  set T : Finset I := (flat lp).toFinset with hT
  let cf : (T → A) → I → PathCover X U pt := fun f k =>
    if h : k ∈ T then (f ⟨k, h⟩ : PathCover X U pt) else c₀
  have hex : ∀ f : T → A, ∃ l, IsCycOn (X □ Λ) Set.univ l ∧
      ∀ k ∈ flat lp, ∀ e' : Sym2 V, Sym2.map (·, k) e' ∈ cE l ↔ e' ∈ (cf f k).edges :=
    fun f => exists_cycle (cf f) hα hβ hC0 hrung hne hnd hch hfirst hlast hlayers
  let Φ : (T → A) → Finset (Sym2 (V × I)) := fun f => (cE (Classical.choose (hex f))).toFinset
  have hΦmem : ∀ f, Φ f ∈ hamCycleSet (X □ Λ) :=
    fun f => ⟨_, (Classical.choose_spec (hex f)).1, rfl⟩
  have hΦinj : Function.Injective Φ := by
    intro f g hfg
    funext ⟨k, hk⟩
    have hk' : k ∈ flat lp := List.mem_toFinset.mp hk
    have hedges : (cf f k).edges = (cf g k).edges := by
      ext e'
      rw [← (Classical.choose_spec (hex f)).2 k hk' e',
        ← (Classical.choose_spec (hex g)).2 k hk' e', ← List.mem_toFinset, ← List.mem_toFinset]
      change _ ∈ Φ f ↔ _ ∈ Φ g
      rw [hfg]
    have hf : cf f k = (f ⟨k, hk⟩ : PathCover X U pt) := by simp [cf, hk]
    have hg : cf g k = (g ⟨k, hk⟩ : PathCover X U pt) := by simp [cf, hk]
    rw [hf, hg] at hedges
    exact Subtype.ext (hA (f ⟨k, hk⟩).2 (g ⟨k, hk⟩).2 hedges)
  calc A.card ^ (flat lp).length = Nat.card (T → A) := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
          Fintype.card_coe, hT, List.toFinset_card_of_nodup hnd]
    _ = (Set.range Φ).ncard := (Set.ncard_range_of_injective hΦinj).symm
    _ ≤ (hamCycleSet (X □ Λ)).ncard := by
        apply Set.ncard_le_ncard
        · rintro _ ⟨f, rfl⟩; exact hΦmem f
        · exact Set.toFinite _

end Splicing
