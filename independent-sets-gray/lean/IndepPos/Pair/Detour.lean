module

public import IndepPos.Pair.Sweep

/-!
# Detours which cover the omitted copies

`U` is the set of the available vertices of a block, `K` the set of the kept ones. Given four edges `(y i, y' i)` of the
kept part, there are four detours `M i`, from `y i` to a neighbour of `y' i`, which cover together all independent subsets of
`U` not contained in `K`, each once. This is proved by enlarging `K` step by step (`StepOut`), in two cases:

* some `d ∈ K` has no neighbour in `U`; the edges do not change `d`;
* every element of `U` has a neighbour in `U`, and the number of elements of `U \ K` is a multiple of four.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- `(y, y')` is an edge of the cube of `K` which does not change an element of `D`. -/
def Us (H : SimpleGraph V) [DecidableRel H.Adj] (K D : Finset V) (y y' : Finset V) : Prop :=
  y ∈ sub H K ∧ y' ∈ sub H K ∧ ∃ r ∈ K, r ∉ D ∧ y' = tog r y

/-- Four detours covering what is in the cube of `K'` and not in the cube of `K`. -/
structure Det (H : SimpleGraph V) [DecidableRel H.Adj] (K K' : Finset V) (y y' : Fin 4 → Finset V)
    (M : Fin 4 → List (Finset V)) : Prop where
  nodup : ∀ i, (M i).Nodup
  chain : ∀ i, (y i :: M i).IsChain Step
  last : ∀ i, ∀ z ∈ (y i :: M i).getLast?, Step z (y' i)
  mem : ∀ Y, (∃ i, Y ∈ M i) ↔ Y ∈ sub H K' ∧ Y ∉ sub H K
  disj : ∀ i j, i ≠ j → ∀ Y ∈ M i, Y ∉ M j

/-- Detours with an edge left for the next step. -/
structure StepOut (H : SimpleGraph V) [DecidableRel H.Adj] (K K' D : Finset V) (y y' : Fin 4 → Finset V)
    (M : Fin 4 → List (Finset V)) (u u' : Fin 4 → Finset V) : Prop extends Det H K K' y y' M where
  us : ∀ i, Us H K' D (u i) (u' i)
  pos : ∀ i, (M i = [] ∧ u i = y i ∧ u' i = y' i) ∨ ∃ A B, M i = A ++ u i :: u' i :: B

/-- Insertion of a detour in a detour. -/
lemma splice {y y' u u' : Finset V} {M M' : List (Finset V)}
    (h : (M = [] ∧ u = y ∧ u' = y') ∨ ∃ A B, M = A ++ u :: u' :: B) (hn : M.Nodup) (hc : (y :: M).IsChain Step)
    (hl : ∀ z ∈ (y :: M).getLast?, Step z y') (hn' : M'.Nodup) (hc' : (u :: M').IsChain Step)
    (hl' : ∀ z ∈ (u :: M').getLast?, Step z u') (hd : ∀ Y ∈ M, Y ∉ M') :
    ∃ L : List (Finset V), L.Nodup ∧ (∀ Y, Y ∈ L ↔ Y ∈ M ∨ Y ∈ M') ∧ (y :: L).IsChain Step ∧
      ∀ z ∈ (y :: L).getLast?, Step z y' := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨A, B, rfl⟩
  · exact ⟨M', hn', by simp, hc', hl'⟩
  · rw [← List.cons_append] at hc hl
    obtain ⟨c1, c2, c3⟩ := List.isChain_append.1 hc
    rw [List.isChain_cons_cons] at c2
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hn
    obtain ⟨n4, n5⟩ := List.nodup_cons.1 n2
    refine ⟨A ++ ((u :: M') ++ (u' :: B)), ?_, fun Y => ?_, ?_, fun z hz => ?_⟩
    · refine List.nodup_append.2 ⟨n1, List.nodup_append.2 ⟨List.nodup_cons.2 ⟨hd u (by simp), hn'⟩, n5, ?_⟩, ?_⟩
      · rintro a ha b hb rfl
        rcases List.mem_cons.1 ha with rfl | ha
        · exact n4 hb
        · exact hd a (by rw [List.mem_append]; exact Or.inr (List.mem_cons_of_mem _ hb)) ha
      · rintro a ha b hb rfl
        rcases List.mem_append.1 hb with hb | hb
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact n3 a ha a (by simp) rfl
          · exact hd a (List.mem_append_left _ ha) hb
        · exact n3 a ha a (List.mem_cons_of_mem _ hb) rfl
    · simp only [List.mem_append, List.mem_cons]; tauto
    · rw [← List.cons_append]
      refine List.isChain_append.2 ⟨c1, List.isChain_append.2 ⟨hc', c2.2, fun x hx w hw => ?_⟩, fun x hx w hw => ?_⟩
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        rw [← hw]; exact hl' x hx
      · simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        rw [← hw]; exact c3 x hx u (by simp)
    · refine hl z ?_
      rw [← List.cons_append, List.getLast?_append, List.getLast?_append] at hz
      rw [List.getLast?_append, List.getLast?_cons_cons]
      obtain ⟨w, hw⟩ : ∃ w, (u' :: B).getLast? = some w := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
      rw [hw] at hz ⊢
      exact hz

lemma combine {K K' U D : Finset V} (hKK' : K ⊆ K') (hK'U : K' ⊆ U) {y y' u u' : Fin 4 → Finset V}
    {M M' : Fin 4 → List (Finset V)} (h : StepOut H K K' D y y' M u u') (h' : Det H K' U u u' M') :
    ∃ L, Det H K U y y' L := by
  have hd : ∀ i j, ∀ Y ∈ M i, Y ∉ M' j := fun i j Y hY hY' =>
    ((h'.mem Y).1 ⟨j, hY'⟩).2 ((h.mem Y).1 ⟨i, hY⟩).1
  have key := fun i => splice (h.pos i) (h.nodup i) (h.chain i) (h.last i) (h'.nodup i) (h'.chain i) (h'.last i)
    (hd i i)
  choose L h1 h2 h3 h4 using key
  refine ⟨L, h1, h3, h4, fun Y => ?_, fun i j hij Y hY hY' => ?_⟩
  · have e : (∃ i, Y ∈ L i) ↔ (∃ i, Y ∈ M i) ∨ ∃ i, Y ∈ M' i := by simp only [h2, exists_or]
    rw [e, h.mem, h'.mem]
    have a1 := @sub_mono V _ _ H _ K K' hKK'
    have a2 := @sub_mono V _ _ H _ K' U hK'U
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨a2 h, h'⟩
      · exact ⟨h, fun hc => h' (a1 hc)⟩
    · rintro ⟨h, h'⟩
      by_cases hc : Y ∈ sub H K'
      · exact Or.inl ⟨hc, h'⟩
      · exact Or.inr ⟨h, hc⟩
  · rcases (h2 i Y).1 hY with a | a <;> rcases (h2 j Y).1 hY' with b | b
    · exact h.disj i j hij Y a b
    · exact hd i j Y a b
    · exact hd j i Y b a
    · exact h'.disj i j hij Y a b

/-- One detour through a double copy. -/
lemma unit {K : Finset V} (hp : ∀ r ∈ K, (K.filter fun x => H.Adj r x).card ≤ 1) {y : Finset V} {r d a : V}
    (hr : r ∈ K) (hy : y ∈ sub H K) (hy' : tog r y ∈ sub H K) (hd : d ∉ K) {C : Finset V} (hC : C = ∅ ∨ C = {d}) :
    ∃ (M A B : List (Finset V)) (u : Finset V), M = A ++ u :: tog r u :: B ∧ M.Nodup ∧
      (∀ Y, Y ∈ M ↔ ∃ Z ∈ sub H K, Y = symmDiff Z {a} ∨ Y = symmDiff (symmDiff Z {d}) {a}) ∧
      (symmDiff y C :: M).IsChain Step ∧ ∀ z ∈ (symmDiff y C :: M).getLast?, Step z (tog r (symmDiff y C)) := by
  obtain ⟨t₁, t₂, hL, hlast⟩ := ham_double hp hr hy hy' hd hC
  set P := symmDiff y C :: t₁ ++ symmDiff y (tog d C) :: symmDiff (tog r y) (tog d C) :: t₂ with hP
  refine ⟨P.map (fun Y => symmDiff Y {a}), (symmDiff y C :: t₁).map (fun Y => symmDiff Y {a}),
    t₂.map (fun Y => symmDiff Y {a}), symmDiff (symmDiff y (tog d C)) {a}, ?_, hL.nodup.map (shift_injective _),
    fun Y => ?_, ?_, fun z hz => ?_⟩
  · rw [hP, tog_symmDiff, tog_symmDiff]; simp
  · rw [List.mem_map]
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨Z, hZ, h | h⟩ := (hL.mem X).1 hX
      · exact ⟨Z, hZ, Or.inl (by rw [h])⟩
      · exact ⟨Z, hZ, Or.inr (by rw [h])⟩
    · rintro ⟨Z, hZ, rfl | rfl⟩
      · exact ⟨Z, (hL.mem Z).2 ⟨Z, hZ, Or.inl rfl⟩, rfl⟩
      · exact ⟨symmDiff Z {d}, (hL.mem _).2 ⟨Z, hZ, Or.inr rfl⟩, rfl⟩
  · refine List.isChain_cons.2 ⟨fun w hw => ?_, chain_shift hL.chain {a}⟩
    rw [hP] at hw
    simp only [List.cons_append, List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    rw [← hw]; exact step_symmDiff_singleton _ _
  · have h1 : P.getLast? = some (symmDiff (tog r y) C) := by rw [hP, List.getLast?_append, hlast]; rfl
    have hne : P.map (fun Y => symmDiff Y {a}) ≠ [] := by rw [hP]; simp
    rw [List.getLast?_cons_of_ne_nil hne, List.getLast?_map, h1, Option.map_some, Option.mem_def, Option.some.injEq] at hz
    rw [← hz, tog_symmDiff]
    exact (step_symmDiff_singleton _ _).symm

/-- Independent subsets of a component have at most one element. -/
lemma mem_sub_cp {K : Finset V} (hK : ∀ r ∈ K, (K.filter fun x => H.Adj r x).card ≤ 1) {r : V} (hr : r ∈ K)
    {u : Finset V} : u ∈ sub H (cp H K r) ↔ u = ∅ ∨ ∃ x ∈ cp H K r, u = {x} := by
  constructor
  · intro hu
    obtain ⟨h1, h2⟩ := mem_sub.1 hu
    rcases u.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, h1 hx, eq_singleton_iff_unique_mem.2 ⟨hx, fun z hz => ?_⟩⟩
      have a1 := h1 hx; have a2 := h1 hz
      rw [cp, mem_insert] at a1 a2
      rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
      · rw [a1, a2]
      · exact absurd (mem_filter.1 a2).2 (by rw [← a1]; exact h2 x hx z hz)
      · exact absurd (mem_filter.1 a1).2 (by rw [← a2]; exact h2 z hz x hx)
      · exact card_le_one.1 (hK r hr) z a2 x a1
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact empty_mem_sub _
    · refine mem_sub.2 ⟨singleton_subset_iff.2 hx, fun a ha b hb => ?_⟩
      rw [mem_singleton.1 ha, mem_singleton.1 hb]; exact H.irrefl

lemma cp_card {K : Finset V} (hK : ∀ r ∈ K, (K.filter fun x => H.Adj r x).card ≤ 1) {r : V} (hr : r ∈ K) :
    (cp H K r).card ≤ 2 := (card_insert_le _ _).trans (by have := hK r hr; omega)

/-- `K` is a union of components of `U`. -/
def Closed (H : SimpleGraph V) (U K : Finset V) : Prop := K ⊆ U ∧ ∀ r ∈ K, ∀ r' ∈ U, H.Adj r r' → r' ∈ K

lemma cp_disj {U K : Finset V} (hcl : Closed H U K) {a : V} (ha : a ∈ U) (haK : a ∉ K) : Disjoint (cp H U a) K := by
  rw [disjoint_left]
  intro x hx hxK
  rcases mem_insert.1 hx with rfl | hx
  · exact haK hxK
  · exact haK (hcl.2 x hxK a ha (mem_filter.1 hx).2.symm)

lemma closed_union {U K : Finset V} (hp : ∀ r ∈ U, (U.filter fun x => H.Adj r x).card ≤ 1) (hcl : Closed H U K) {a : V}
    (ha : a ∈ U) : Closed H U (cp H U a ∪ K) := by
  refine ⟨union_subset (cp_subset ha) hcl.1, fun r hr r' hr' hadj => ?_⟩
  rcases mem_union.1 hr with hr | hr
  · by_contra hc
    rw [mem_union, not_or] at hc
    exact cp_no_edge hp ha r hr r' (mem_sdiff.2 ⟨hr', hc.1⟩) hadj
  · exact mem_union_right _ (hcl.2 r hr r' hr' hadj)

lemma cp_no_edge' {U K : Finset V} (hp : ∀ r ∈ U, (U.filter fun x => H.Adj r x).card ≤ 1) (hcl : Closed H U K) {a : V}
    (ha : a ∈ U) (haK : a ∉ K) : ∀ x ∈ cp H U a, ∀ b ∈ K, ¬ H.Adj x b := fun x hx b hb =>
  cp_no_edge hp ha x hx b (mem_sdiff.2 ⟨hcl.1 hb, fun hc => disjoint_left.1 (cp_disj hcl ha haK) hc hb⟩)

/-- New sets when a component is added. -/
lemma mem_add_cp {U K : Finset V} (hp : ∀ r ∈ U, (U.filter fun x => H.Adj r x).card ≤ 1) (hcl : Closed H U K) {a : V}
    (ha : a ∈ U) (haK : a ∉ K) (Y : Finset V) :
    (Y ∈ sub H (cp H U a ∪ K) ∧ Y ∉ sub H K) ↔ ∃ x ∈ cp H U a, ∃ Z ∈ sub H K, Y = symmDiff Z {x} := by
  have hd := cp_disj hcl ha haK
  rw [sub_product hd (cp_no_edge' hp hcl ha haK)]
  constructor
  · rintro ⟨⟨u, hu, z, hz, rfl⟩, h⟩
    rcases (mem_sub_cp hp ha).1 hu with rfl | ⟨x, hx, rfl⟩
    · rw [show symmDiff ∅ z = z from bot_symmDiff z] at h; exact absurd hz h
    · exact ⟨x, hx, z, hz, symmDiff_comm _ _⟩
  · rintro ⟨x, hx, Z, hZ, rfl⟩
    refine ⟨⟨{x}, (mem_sub_cp hp ha).2 (Or.inr ⟨x, hx, rfl⟩), Z, hZ, symmDiff_comm _ _⟩, fun hc => ?_⟩
    have hxZ : x ∉ Z := fun h => disjoint_left.1 hd hx ((mem_sub.1 hZ).1 h)
    have : x ∈ symmDiff Z {x} := by rw [mem_symmDiff_singleton hxZ]; exact mem_insert_self _ _
    exact disjoint_left.1 hd hx ((mem_sub.1 hc).1 this)

/-- Splitting off an element without neighbours. -/
lemma mem_sub_single {K : Finset V} {d : V} (hd : d ∈ K) (hs : ∀ r ∈ K, ¬ H.Adj d r) (Y : Finset V) :
    Y ∈ sub H K ↔ ∃ Z ∈ sub H (K.erase d), Y = Z ∨ Y = symmDiff Z {d} := by
  constructor
  · intro hY
    obtain ⟨h1, h2⟩ := mem_sub.1 hY
    have hZ : Y.erase d ∈ sub H (K.erase d) := mem_sub.2 ⟨erase_subset_erase _ h1, fun a ha b hb =>
      h2 a (mem_erase.1 ha).2 b (mem_erase.1 hb).2⟩
    refine ⟨Y.erase d, hZ, ?_⟩
    by_cases hdY : d ∈ Y
    · right; rw [mem_symmDiff_singleton (notMem_erase d Y), insert_erase hdY]
    · left; rw [erase_eq_of_notMem hdY]
  · rintro ⟨Z, hZ, rfl | rfl⟩
    · exact sub_mono (erase_subset _ _) hZ
    · obtain ⟨h1, h2⟩ := mem_sub.1 hZ
      have hdZ : d ∉ Z := fun h => notMem_erase d K (h1 h)
      rw [mem_symmDiff_singleton hdZ]
      refine mem_sub.2 ⟨insert_subset hd (h1.trans (erase_subset _ _)), fun a ha b hb hadj => ?_⟩
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · rw [ha', hb'] at hadj; exact H.irrefl hadj
      · rw [ha'] at hadj; exact hs b (mem_erase.1 (h1 hb')).2 hadj
      · rw [hb'] at hadj; exact hs a (mem_erase.1 (h1 ha')).2 hadj.symm
      · exact h2 a ha' b hb' hadj

/-! ## First case -/

lemma step_single {U K : Finset V} (hp : ∀ r ∈ U, (U.filter fun x => H.Adj r x).card ≤ 1) (hcl : Closed H U K) {d : V}
    (hd : d ∈ K) (hs : ∀ r ∈ U, ¬ H.Adj d r) (hne : K ≠ U) {y y' : Fin 4 → Finset V} (hy : ∀ i, Us H K {d} (y i) (y' i)) :
    ∃ K', K ⊂ K' ∧ Closed H U K' ∧ ∃ M u u', StepOut H K K' {d} y y' M u u' := by
  obtain ⟨a, ha, haK⟩ := exists_of_ssubset (hcl.1.ssubset_of_ne hne)
  have hpK : ∀ r ∈ K.erase d, ((K.erase d).filter fun x => H.Adj r x).card ≤ 1 := fun r hr =>
    (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans hcl.1))).trans (hp r (hcl.1 (mem_erase.1 hr).2))
  have hsK : ∀ r ∈ K, ¬ H.Adj d r := fun r hr => hs r (hcl.1 hr)
  -- detour through the copy of `x`
  have hunit : ∀ (i : Fin 4) (x : V), ∃ (M A B : List (Finset V)) (r : V) (u : Finset V), r ∈ K ∧ r ∉ ({d} : Finset V) ∧
      M = A ++ u :: tog r u :: B ∧ M.Nodup ∧ (∀ Y, Y ∈ M ↔ ∃ Z ∈ sub H K, Y = symmDiff Z {x}) ∧
      (y i :: M).IsChain Step ∧ ∀ z ∈ (y i :: M).getLast?, Step z (y' i) := by
    intro i x
    obtain ⟨h1, h2, r, hr, hrd, h3⟩ := hy i
    have hrd' : r ≠ d := fun h => hrd (mem_singleton.2 h)
    have hZ : (y i).erase d ∈ sub H (K.erase d) := mem_sub.2 ⟨erase_subset_erase _ (mem_sub.1 h1).1, fun a ha b hb =>
      (mem_sub.1 h1).2 a (mem_erase.1 ha).2 b (mem_erase.1 hb).2⟩
    have e1 : tog r ((y i).erase d) = (y' i).erase d := by
      rw [h3]; ext z
      by_cases hz : z = r
      · subst hz; simp [mem_tog, hrd']
      · rw [mem_tog_of_ne hz, mem_erase, mem_erase, mem_tog_of_ne hz]
    have hZ' : tog r ((y i).erase d) ∈ sub H (K.erase d) := by
      rw [e1]
      exact mem_sub.2 ⟨erase_subset_erase _ (mem_sub.1 h2).1, fun a ha b hb =>
        (mem_sub.1 h2).2 a (mem_erase.1 ha).2 b (mem_erase.1 hb).2⟩
    obtain ⟨C, hC, hyC⟩ : ∃ C : Finset V, (C = ∅ ∨ C = {d}) ∧ symmDiff ((y i).erase d) C = y i := by
      by_cases hdy : d ∈ y i
      · exact ⟨{d}, Or.inr rfl, by rw [mem_symmDiff_singleton (notMem_erase d _), insert_erase hdy]⟩
      · exact ⟨∅, Or.inl rfl, by rw [erase_eq_of_notMem hdy]; exact symmDiff_bot _⟩
    obtain ⟨M, A, B, u, m1, m2, m3, m4, m5⟩ := unit (a := x) hpK (mem_erase.2 ⟨hrd', hr⟩) hZ hZ' (notMem_erase d K) hC
    rw [hyC] at m4 m5
    refine ⟨M, A, B, r, u, hr, hrd, m1, m2, fun Y => ?_, m4, by rw [h3]; exact m5⟩
    rw [m3]
    constructor
    · rintro ⟨Z, hZ, h | h⟩
      · exact ⟨Z, (mem_sub_single hd hsK Z).2 ⟨Z, hZ, Or.inl rfl⟩, h⟩
      · exact ⟨symmDiff Z {d}, (mem_sub_single hd hsK _).2 ⟨Z, hZ, Or.inr rfl⟩, h⟩
    · rintro ⟨Z, hZ, h⟩
      obtain ⟨Z', hZ', e | e⟩ := (mem_sub_single hd hsK Z).1 hZ
      · exact ⟨Z', hZ', Or.inl (by rw [h, e])⟩
      · exact ⟨Z', hZ', Or.inr (by rw [h, e])⟩
  choose MM A B r u h1 h2 h3 h4 h5 h6 h7 using hunit
  -- at most two copies are added
  set F := cp H U a with hF
  have hFc : F.toList.length ≤ 2 := by rw [length_toList]; exact cp_card hp ha
  have hd' := cp_disj hcl ha haK
  have hmemM : ∀ (i : Fin 4) (Y : Finset V), (Y ∈ (F.toList[(i : ℕ)]?).elim [] (fun x => MM i x)) ↔
      ∃ x, F.toList[(i : ℕ)]? = some x ∧ ∃ Z ∈ sub H K, Y = symmDiff Z {x} := by
    intro i Y
    cases hx : F.toList[(i : ℕ)]? with
    | none => simp
    | some x => simp [h5]
  have hxF : ∀ (i : Fin 4) x, F.toList[(i : ℕ)]? = some x → x ∈ F := fun i x hx =>
    mem_toList.1 (List.mem_of_getElem? hx)
  have hdet : Det H K (F ∪ K) y y' (fun i => (F.toList[(i : ℕ)]?).elim [] (fun x => MM i x)) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun Y => ?_, fun i j hij Y hY hY' => ?_⟩
    · cases F.toList[(i : ℕ)]? with
      | none => simp
      | some x => exact h4 i x
    · cases F.toList[(i : ℕ)]? with
      | none => simp
      | some x => exact h6 i x
    · cases F.toList[(i : ℕ)]? with
      | none =>
        intro z hz
        simp only [Option.elim, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hz
        obtain ⟨-, -, r, -, -, h⟩ := hy i
        exact ⟨r, by rw [← hz, h]⟩
      | some x => exact h7 i x
    · rw [mem_add_cp hp hcl ha haK]
      simp only [hmemM]
      constructor
      · rintro ⟨i, x, hx, h⟩; exact ⟨x, hxF i x hx, h⟩
      · rintro ⟨x, hx, h⟩
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem (mem_toList.2 hx)
        exact ⟨⟨k, by have := lt_of_lt_of_le hk hFc; omega⟩, x, by rw [List.getElem?_eq_getElem hk, hkx], h⟩
    · obtain ⟨x, hx, Z, hZ, e⟩ := (hmemM i Y).1 hY
      obtain ⟨x', hx', Z', hZ', e'⟩ := (hmemM j Y).1 hY'
      have a1 : x ∉ Z := fun h => disjoint_left.1 hd' (hxF i x hx) ((mem_sub.1 hZ).1 h)
      have a2 : x ∉ Z' := fun h => disjoint_left.1 hd' (hxF i x hx) ((mem_sub.1 hZ').1 h)
      have a3 : x' ∉ Z' := fun h => disjoint_left.1 hd' (hxF j x' hx') ((mem_sub.1 hZ').1 h)
      have a4 : x ∈ Y := by rw [e, mem_symmDiff_singleton a1]; exact mem_insert_self _ _
      rw [e', mem_symmDiff_singleton a3] at a4
      have hxx := (mem_insert.1 a4).resolve_right a2
      rw [hxx] at hx
      obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.1 hx
      obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.1 hx'
      exact hij (Fin.ext ((F.nodup_toList.getElem_inj_iff).1 (hi'.trans hj'.symm)))
  refine ⟨F ∪ K, ⟨subset_union_right, fun h => haK (h (mem_union_left _ (mem_insert_self _ _)))⟩, closed_union hp hcl ha,
    _, fun i => (F.toList[(i : ℕ)]?).elim (y i) (fun x => u i x),
    fun i => (F.toList[(i : ℕ)]?).elim (y' i) (fun x => tog (r i x) (u i x)), hdet, fun i => ?_, fun i => ?_⟩
  · have hm := fun Y hY => ((hdet.mem Y).1 ⟨i, hY⟩).1
    cases hx : F.toList[(i : ℕ)]? with
    | none =>
      obtain ⟨b1, b2, r, b3, b4, b5⟩ := hy i
      exact ⟨sub_mono subset_union_right b1, sub_mono subset_union_right b2, r, mem_union_right _ b3, b4, b5⟩
    | some x =>
      rw [hx] at hm
      refine ⟨hm _ ?_, hm _ ?_, r i x, mem_union_right _ (h1 i x), h2 i x, rfl⟩ <;>
        simp only [Option.elim] <;> rw [h3 i x] <;> simp
  · cases F.toList[(i : ℕ)]? with
    | none => exact Or.inl ⟨rfl, rfl, rfl⟩
    | some x => exact Or.inr ⟨A i x, B i x, h3 i x⟩

theorem detours_single {U : Finset V} (hp : ∀ r ∈ U, (U.filter fun x => H.Adj r x).card ≤ 1) {d : V}
    (hs : ∀ r ∈ U, ¬ H.Adj d r) (k : ℕ) : ∀ K : Finset V, (U \ K).card ≤ k → Closed H U K → d ∈ K →
    ∀ y y' : Fin 4 → Finset V, (∀ i, Us H K {d} (y i) (y' i)) → ∃ M, Det H K U y y' M := by
  have hbase : ∀ y y' : Fin 4 → Finset V, (∀ i, Us H U {d} (y i) (y' i)) → Det H U U y y' fun _ => [] := by
    intro y y' hy
    refine ⟨fun i => List.nodup_nil, fun i => List.isChain_singleton _, fun i z hz => ?_, fun Y => ?_, fun i j _ Y hY => ?_⟩
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hz
      obtain ⟨-, -, r, -, -, h⟩ := hy i
      exact ⟨r, by rw [← hz, h]⟩
    · simp
    · simp at hY
  induction k with
  | zero =>
    intro K hK hcl _ y y' hy
    have : K = U := subset_antisymm hcl.1 (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (Nat.le_zero.1 hK)))
    subst this
    exact ⟨_, hbase y y' hy⟩
  | succ k ih =>
    intro K hK hcl hd y y' hy
    by_cases hne : K = U
    · subst hne; exact ⟨_, hbase y y' hy⟩
    obtain ⟨K', h1, h2, M, u, u', h3⟩ := step_single hp hcl hd hs hne hy
    have h4 : (U \ K').card < (U \ K).card := by
      refine card_lt_card ⟨sdiff_subset_sdiff subset_rfl h1.1, fun h => ?_⟩
      obtain ⟨x, hx, hxK⟩ := exists_of_ssubset h1
      exact (mem_sdiff.1 (h (mem_sdiff.2 ⟨h2.1 hx, hxK⟩))).2 hx
    obtain ⟨M', h5⟩ := ih K' (by omega) h2 (h1.1 hd) u u' h3.us
    exact combine h1.1 h2.1 h3 h5

end IndepPos
